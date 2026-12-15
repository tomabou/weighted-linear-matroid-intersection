import WMI.SearchTreeTargets
import WMI.SearchTallRows

/-!
# Static per-cut allocation, independent of the queried rows

The line count used below is the side's cap, not a predicted list of
query IDs. Every smaller actual line count has the same protected
prefix and sufficient output space.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}
open WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache
variable {side : Bool} {C : Slots b} {B : Panel b} {M : Gather.Meta}
variable {vs : Seen} {enc : K ≃ Fin q} {rows : Node → ℕ} {out : ℕ}

theorem limits_le (lim : Gather.Limits B n d) (le : m≤n) :
    Gather.Limits B m d := by
  have act := Nat.mul_le_mul_left B.slots.k le
  have oth := Nat.mul_le_mul_right B.slots.k le
  exact ⟨(Nat.add_le_add_left act _).trans lim.separate,
    (Nat.add_le_add_left (Nat.add_le_add_right oth _) _).trans lim.capacity,
    lim.fit,lim.scale,(Nat.add_le_add_left (Nat.mul_le_mul_right _ act) _).trans_lt lim.spare,
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ act) _).trans lim.enough,
    lim.stripes,lim.planes,le.trans_lt lim.rows⟩

theorem gap_le (gap : Gather.Numeric.Gap b M a h n B.flags side) (le : m≤n) :
    Gather.Numeric.Gap b M a h m B.flags side :=
  ⟨gap.head,gap.low,(Nat.add_le_add_left le _).trans gap.line,gap.top,gap.fit⟩

structure Allocation (A : Priority.Stage c F₀ F₁) (enc : K ≃ Fin q) (M : Gather.Meta)
    (B : Panel b) (side : Bool) (l k out a h d n cap : ℕ) : Prop where
  order : B.slots.cols=targets A side l k
  width : B.planes = planes r
  stride : B.stride=q
  fields : B.fields=out+(enc 0).val
  lim : Gather.Limits B cap d
  gap : Gather.Numeric.Gap b M a h cap B.flags side
  space : out+B.slots.k*(cap*q)≤B.flags
  sources : M.sources+Gather.Numeric.degree r n side*planes r≤h
  targets : M.targets+B.slots.k*(1+planes r)≤h
  records : B.table+2*(B.slots.k*B.slots.L)≤h

open WMI.PivotCache.Seed
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n}

theorem allocated (aligned : Twin.Aligned π σ τ book A)
    (sl : Slice A.q.graph f l k)
    (space : Allocation A enc M B side l k out a h d n (caps side))
    (work : Work (supply A) caps U ys) :
    let vs := Dual.inputs side ys
    Gather.Layout A enc M B out h d f side vs
      (Gather.rowID (Gather.Numeric.rows book Z side) vs) := by
  intro vs
  have le : vs.length≤caps side := work.quota side
  have start := space.gap.low
  have inner := space.gap.line
  have upper := space.gap.top
  refine ⟨space.width,space.stride,space.fields,limits_le space.lim le,by omega,
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q le)) _).trans space.space,
    ?_,space.targets,space.records,by omega,target_order sl space.order (work.callers _),
    fun _ _ _ _ => sl.support _ _⟩
  intro i hi
  rw [Gather.rowID,dite_eq_left hi]
  have col := Gather.Numeric.bound Z aligned (work.callers side _ (List.getElem_mem hi))
  have next := Nat.mul_le_mul_right (planes r) (Nat.succ_le_of_lt col)
  rw [Nat.succ_mul] at next
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left next _).trans space.sources

end WMI.Search.Build

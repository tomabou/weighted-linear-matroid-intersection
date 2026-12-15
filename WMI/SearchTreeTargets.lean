import WMI.SearchTreeSupply
import WMI.SearchNumericSlots

/-!
# Live projections of the two physically sorted target banks

The slots need cover only active current targets. Old and punched
positions are allowed to be holes anywhere inside the interval.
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

theorem Slice.support (sl : Slice g f l k) (v x : Node) :
    f.dag.support v x=g.dag.support v x := by
  rcases v with ⟨i,p⟩|_ <;> rcases x with _|⟨j,w⟩ <;> try rfl
  change ((i == j) && f.edge i p w)=((i == j) && g.edge i p w)
  rw [Frozen.edge,Frozen.edge,sl.adjacency,sl.spent]

theorem Slice.targets (sl : Slice g f l k) :
    f.dag.columns=(suffixAt g l).filter (fun x => decide (g.rank x<k)) := by
  change (f.cols.filter (fun x => decide (f.rank x<f.cut)))=_
  rw [sl.cols,sl.rank,sl.upper]

theorem Slice.member (sl : Slice g f l k) (x : Node) (hx : x∈f.dag.columns) : x∈g.cols := by
  rw [sl.targets] at hx
  exact (List.mem_filter.mp (List.mem_filter.mp hx).1).1

theorem eligible_of_support (sl : Slice A.q.graph f l k) (i : Bool) (id : ℕ)
    (x : Node) (hx : x∈f.dag.columns) (edge : f.dag.support (.source i id) x=true) :
    Stripe.Eligible A i x := by
  rw [sl.support] at edge
  cases x with
  | source => contradiction
  | target u z =>
    obtain ⟨same,he⟩ := (Bool.and_eq_true _ _).mp edge
    have eq : i=u := beq_iff_eq.mp same
    subst u
    have mem := (A.q.graph.mem_row A.q.graph.cols i id z).mpr ⟨sl.member _ hx,he⟩
    cases i
    · obtain ⟨live,_,e,_,tag,free,_⟩ := (Priority.row_left A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mp mem
      subst z;exact ⟨e,rfl,free,live⟩
    · obtain ⟨live,i,_,_,tag,_⟩ := (Priority.row_right A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mp mem
      subst z;exact ⟨i,rfl,live⟩

noncomputable def targets (A : Priority.Stage c F₀ F₁) (side : Bool) (l k : ℕ) : Seen := by
  classical
  exact ((suffixAt A.q.graph l).filter (fun x => decide (A.q.graph.rank x<k))).filter
    (fun x => decide (Stripe.Eligible A side x))

theorem target_rows (sl : Slice A.q.graph f l k) (i : Bool) (id : ℕ) :
    table (targets A i l k) f.dag.support (.source i id) =
      table f.dag.columns f.dag.support (.source i id) := by
  unfold table targets
  rw [←sl.targets,List.filter_filter]
  apply List.filter_congr
  intro x hx
  cases edge : f.dag.support (.source i id) x with
  | false => simp
  | true =>
    have eligible := eligible_of_support sl i id x hx edge
    simp [eligible]

theorem target_order (sl : Slice A.q.graph f l k)
    (eq : C.cols=targets A side l k)
    (caller : ∀ v∈vs, Stripe.Caller A side v) :
    ∀ v∈vs, table C.cols f.dag.support v=table f.dag.columns f.dag.support v := by
  intro v hv
  rw [eq]
  cases side
  · obtain ⟨j,rfl⟩ := caller _ hv;exact target_rows sl _ _
  · obtain ⟨e,rfl,_⟩ := caller _ hv;exact target_rows sl _ _

end WMI.Search.Build

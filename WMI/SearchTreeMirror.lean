import WMI.SearchTreeBanks
import WMI.PivotReverseMirrorStep

/-! # The actual maintained reverse baseline and broadcast bank discharge both cores. -/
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
open WMI.PivotCache.Seed WMI.Search.Gather WMI.Search.Gather.Numeric
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)}
variable {book : Twin.Book K r n} {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
variable {γ γ' H ub bb addr before amount : ℕ} {η : ℝ} {P : Twin.Engines enc η γ γ'}
variable {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {hb : 2^H≤b}
variable {T : Site} {inner : Cmd}

open WMI.PivotCache.ReverseMirror

omit [DecidableEq K] in
theorem broadcast_axes {C : Cache K r n} (raw : ReverseMirror.Broadcast enc ρ C s ub H) :
    Tall.Fixed.Broadcast enc (Tall.Fixed.axes ρ C) s ub (2^H) := by
  intro i j lane hl
  unfold Tall.Fixed.axes CrossBlock.permuteAxes at j ⊢
  rw [CrossBlock.pull_left]
  exact raw i (Fin.cast (Tall.Fixed.length ρ C) j) lane hl

set_option maxHeartbeats 1200000 in
omit [DecidableEq E] [DecidableEq K] in
theorem Frame.of_mirror
    (live : ReverseMirror.Place.Live P book s H hb perm ρ)
    (aligned : Twin.Aligned π σ τ book A)
    (size : 2^H≤n+2) (floor : P.cell n≤h) :
    Frame P A π ρ book (TwinDual.VBank.Z P r n H perm) s h H
      (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n) := by
  have R := live.primal.axes.room
  obtain ⟨_,u_end,stage,base,tile⟩ := ReverseMirror.Place.ordered R size
  have endAt := ReverseMirror.Place.limit_cell P R.old
  refine ⟨perm,hb,σ,τ,live.primal,rfl,aligned,size,floor,
    ⟨broadcast_axes live.mirror.u,live.mirror.base,?_,?_⟩⟩
  · have e₄ := (Nat.le_add_right _ _).trans (endAt.trans floor)
    have e₃ := (Nat.le_add_right _ _).trans (tile.trans e₄)
    have e₂ := (Nat.le_add_right _ _).trans (base.trans e₃)
    have e₁ := (Nat.le_add_right _ _).trans (stage.trans e₂)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ r)) _).trans (u_end.trans e₁)
  · have e₄ := (Nat.le_add_right _ _).trans (endAt.trans floor)
    exact base.trans ((Nat.le_add_right _ _).trans (tile.trans e₄))

end WMI.Search.Build

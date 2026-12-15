import WMI.CostReducedBankTwin
import WMI.PivotRebaseMatch
import WMI.PivotTwinDualLayout

/-! At a compact digit boundary the matched dictionaries are carried
from the actual closing GX stage. Only the fresh singleton block
depends on the new digit. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cost.Trace WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h : ℕ} {a : Problem F r n}
variable {s : State b} {e : F ≃ Fin q} {η : ℝ} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d (i+1)} {out : WMI.Cost.Wide.Semantic.Phase m}
variable {B : Twin.Book F r keep.card}

def close (m : Current a keep d (i+1)) (out : WMI.Cost.Wide.Semantic.Phase m) (full : out.state.deficit=0) :
    Current a keep d i :=
  (congrArg (GX.Perfect _ _) (Wide.next_goal m)).mp (out.q.hp.finish full)

theorem close_data (full : out.state.deficit=0) :
    (close m out full).A₀=out.state.A₀.submatrix id Sum.inl ∧
    (close m out full).A₁=out.state.A₁.submatrix id Sum.inl ∧
    (close m out full).b=out.state.extract full ∧
    (close m out full).π=out.state.ρ.symm ∧
    (close m out full).u=(out.q.hp.finish full).u ∧
    (close m out full).v=(out.q.hp.finish full).v := by
  have aux {W W' : Kept keep ⊕ Fin r → ℤ} (eq : W=W')
      (U : GX.Perfect (GX.pad (WMI.TensorPrune.restrict a.left keep))
        (GX.pad (WMI.TensorPrune.restrict a.right keep)) W) :
      ((congrArg (GX.Perfect _ _) eq).mp U).A₀=U.A₀ ∧
      ((congrArg (GX.Perfect _ _) eq).mp U).A₁=U.A₁ ∧
      ((congrArg (GX.Perfect _ _) eq).mp U).b=U.b ∧
      ((congrArg (GX.Perfect _ _) eq).mp U).π=U.π ∧
      ((congrArg (GX.Perfect _ _) eq).mp U).u=U.u ∧
      ((congrArg (GX.Perfect _ _) eq).mp U).v=U.v := by
    cases eq;exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact aux (Wide.next_goal m) (out.q.hp.finish full)

theorem compact_seeded {j : ℕ} {prev : Current a keep d (j+2)}
    {last : WMI.Cost.Wide.Semantic.Phase prev} (full : last.state.deficit=0)
    (M : Twin.Aligned (seedEquiv lab) (columnEquiv lab) (columnEquiv lab) B last)
    (empty : ∀ x, (B.cache x).history.length=0)
    (eval : ∀ x, (B.cache x).eval=(B.layout x).A) (side : Bool) :
    Rebase.Seeded (B.cache side) (compactDictionary (Wide.next (close prev last full)) lab side) := by
  have H : (B.cache side).history=[] := List.length_eq_zero_iff.mp (empty side)
  refine ⟨H,?_⟩
  intro x y hy
  have q : (B.cache side).base = (B.layout side).A := by
    rw [←eval]
    ext i j
    simp [Cache.eval,H]
  have Eq := (seedEquiv lab).apply_symm_apply y
  generalize (seedEquiv lab).symm y=j at Eq
  cases j with
  | inr z =>
    have Y : keep.card+r+z.val=y.val := congrArg Fin.val Eq
    omega
  | inl z =>
    rw [q,←Eq]
    unfold compactDictionary
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply]
    obtain ⟨L,R,_,_⟩ := close_data full
    cases side
    · rw [M.left.field,last.q.grid.mat₀]
      change last.state.A₀ x (Sum.inl z)=(close prev last full).A₀ x z
      rw [L]
      rfl
    · rw [M.right.field,last.q.grid.mat₁]
      change last.state.A₁ x (Sum.inl z)=(close prev last full).A₁ x z
      rw [R]
      rfl

theorem compact_freshId (side : Bool) {j : ℕ} (m : Current a keep d (j+1)) :
    Rebase.Identity (compactDictionary (Wide.next m) lab side) := by
  intro i j
  have eq : (⟨keep.card+r+j.val,by unfold Seed.cols;omega⟩:Fin (Seed.cols r keep.card)) =
    seedEquiv lab (.inr j) := rfl
  rw [eq]
  unfold compactDictionary
  rw [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  cases side <;> simp [Scale.initial,pad,Matrix.one_apply,Fin.ext_iff]

end
end WMI.Cost.WideOuter.Reduced

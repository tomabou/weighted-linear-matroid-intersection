import WMI.TensorMinorExec

/-! A nonsingular left block with processed identity columns always has a
nonzero pivot at or below the next diagonal. No supplied pivot choice. -/
namespace WMI.TensorPrune.Gauss
open Matrix
variable {F : Type} [Field F] {n : ℕ}
abbrev Square (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F

def identityBefore (A : Square F n) (p : ℕ) : Prop :=
  ∀ i j, j.val<p → A i j=(1 : Square F n) i j

theorem pivot_exists (A : Square F n) (p : Fin n) (hd : A.det≠0)
    (H : identityBefore A p.val) : ∃ i, p.val≤(i : Fin n).val ∧ A i p≠0 := by
  classical
  by_contra! none
  have hU : IsUnit A := A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  have hI : LinearIndependent F A.col :=
    Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_iff_isUnit.mpr hU)
  let J := Finset.univ.filter fun i : Fin n => i.val<p.val
  have hsum : (∑ j ∈ J, A j p • A.col j) = A.col p := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply]
    by_cases hi : i.val<p.val
    · rw [Finset.sum_eq_single i]
      · rw [H i i hi,Matrix.one_apply_eq,mul_one]
      · intro j hj hj'
        have hlt := (Finset.mem_filter.mp hj).2
        rw [H i j hlt,Matrix.one_apply_ne (Ne.symm hj'),mul_zero]
      · intro hn
        exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    · rw [none i (by omega)]
      apply Finset.sum_eq_zero
      intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      have hne : i≠j := by intro e; subst j; exact hi hlt
      rw [H i j hlt,Matrix.one_apply_ne hne,mul_zero]
  apply hI.notMem_span_image (s:=(J : Set (Fin n))) (x:=p)
  · simp [J]
  · rw [←hsum]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)

end WMI.TensorPrune.Gauss

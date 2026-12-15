import WMI.TensorResidual

/-! A shared-prefix specification of the ordered divide-and-conquer
profile, and its exact optimization consequence. -/
namespace WMI.TensorPrune.Order

open Residual

variable {K P Q : Type} [Field K]
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] {n : ℕ}

def cut (S : Finset (Fin n)) (t : ℕ) : Finset (Fin n) :=
  S.filter fun i => i.val < t

structure Basis (v : Fin n → P) (S : Finset (Fin n)) : Prop where
  indep : LinearIndepOn K v (S : Set (Fin n))
  cover : ∀ t i, i.val < t → v i ∈ Submodule.span K (v '' (cut S t : Set (Fin n)))

private theorem cut_all (S : Finset (Fin n)) : cut S n = S := by
  ext i
  simp [cut]

theorem Basis.combine [FiniteDimensional K P] [FiniteDimensional K Q]
    (U : Fin n → P) (V : Fin n → Q) (L : P →ₗ[K] Q)
    {S T : Finset (Fin n)} (hp : ∀ i ∈ S, V i = L (U i))
    (hU : Basis (K := K) U S) (hY : Basis (K := K) (lower U V L) T) :
    Basis (K := K) (column U V) (S ∪ T) := by
  have sub (J : Finset (Fin n)) (t : ℕ) : cut J t ⊆ cut Finset.univ t := by
    intro i hi
    simp only [cut, Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  have hb (t : ℕ) :=
    union_basis U V L (sub S t) (sub T t)
      (fun i hi => hp i (Finset.mem_filter.mp hi).1)
      (fun i hi => hU.cover t i (Finset.mem_filter.mp hi).2)
      (fun i hi => hY.cover t i (Finset.mem_filter.mp hi).2)
      (hU.indep.mono (Finset.filter_subset _ _))
      (hY.indep.mono (Finset.filter_subset _ _))
  refine ⟨?_, ?_⟩
  · simpa only [cut_all] using (hb n).1
  · intro t i hi
    have hc : cut (S ∪ T) t = cut S t ∪ cut T t := Finset.filter_union _ _ _
    rw [hc, (hb t).2]
    exact Submodule.subset_span ⟨i, by simp [cut, hi], rfl⟩

theorem Basis.replacement {r : ℕ} (A B : Matrix (Fin r) (Fin n) K) (w : Fin n → Int)
    {S : Finset (Fin n)} (h : Basis (K := K) (productColumn A B) S)
    (hw : Antitone w) : ReplacementProfile A B w S := by
  intro i _
  apply Submodule.span_mono _ (h.cover (i.val+1) i (by omega))
  rintro _ ⟨f, hf, rfl⟩
  have hh := Finset.mem_filter.mp hf
  exact ⟨f, ⟨hh.1, hw (show f ≤ i from Nat.lt_succ_iff.mp hh.2)⟩, rfl⟩

end WMI.TensorPrune.Order

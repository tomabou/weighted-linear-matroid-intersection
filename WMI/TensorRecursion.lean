import WMI.TensorOrder
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-! Mathematical correctness of the row-split recursive profile plan.
The witnesses record which invertible minor to use, independently of
the program that computes those witnesses. -/
namespace WMI.TensorPrune.Order

open Residual

variable {K P Q : Type} [Field K]
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q] {n : ℕ}

theorem Basis.pull_linear {v : Fin n → P} {S : Finset (Fin n)} (f : P →ₗ[K] Q)
    (hf : Function.Injective f) (h : Basis (K := K) (f ∘ v) S) : Basis (K := K) v S := by
  constructor
  · change LinearIndependent K (fun e : (S : Set (Fin n)) => v e)
    have hi : LinearIndependent K (f ∘ fun e : (S : Set (Fin n)) => v e) :=
      h.indep
    apply (f.linearIndependent_iff (LinearMap.ker_eq_bot.mpr hf)).mp
    exact hi
  · intro t i hi
    apply (Submodule.apply_mem_span_image_iff_mem_span hf).mp
    rw [Set.image_image]
    exact h.cover t i hi

variable (K)

def splitRows (m z : ℕ) : (Fin (m+z) → K) ≃ₗ[K] ((Fin m → K) × (Fin z → K)) where
  toFun x := (x ∘ Fin.castAdd z, x ∘ Fin.natAdd m)
  invFun e := Fin.addCases e.1 e.2
  left_inv x := funext (Fin.addCases (fun i => by simp) (fun j => by simp))
  right_inv x := Prod.ext (funext (fun i => by simp)) (funext (fun j => by simp))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {K}

theorem leftsplit {m z : ℕ} (x : Fin (m+z) → K) (i : Fin m) :
    (splitRows K m z x).1 i = x (Fin.castAdd z i) := by
  rfl

theorem rightsplit {m z : ℕ} (x : Fin (m+z) → K) (i : Fin z) :
    (splitRows K m z x).2 i = x (Fin.natAdd m i) := by
  rfl

abbrev col {z : ℕ} (A : Matrix (Fin z) (Fin n) K) (j : Fin n) : Fin z → K :=
  fun i => A i j

def top {m z : ℕ} (A : Matrix (Fin (m+z)) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  A.submatrix (Fin.castAdd z) id

def bottom {m z : ℕ} (A : Matrix (Fin (m+z)) (Fin n) K) : Matrix (Fin z) (Fin n) K :=
  A.submatrix (Fin.natAdd m) id

theorem Basis.combine_rows {m z : ℕ} (A : Matrix (Fin (m+z)) (Fin n) K)
    (L : (Fin m → K) →ₗ[K] (Fin z → K)) {S T : Finset (Fin n)}
    (hp : ∀ i ∈ S, col (bottom A) i = L (col (top A) i))
    (hU : Basis (K := K) (col (top A)) S)
    (hY : Basis (K := K) (lower (col (top A)) (col (bottom A)) L) T) :
    Basis (K := K) (col A) (S ∪ T) := by
  apply Basis.pull_linear (splitRows K m z).toLinearMap (splitRows K m z).injective
  exact Basis.combine _ _ L hp hU hY

theorem row_leaf (A : Matrix (Fin 1) (Fin n) K) :
    ∃ S : Finset (Fin n), Basis (K := K) (col A) S ∧ S.card ≤ 1 := by
  classical
  let J := Finset.univ.filter (fun j : Fin n => A 0 j ≠ 0)
  by_cases hJ : J.Nonempty
  · let j := J.min' hJ
    have hj₀ := Finset.min'_mem J hJ
    have hj : A 0 j ≠ 0 := (Finset.mem_filter.mp hj₀).2
    refine ⟨{j}, ⟨?_, ?_⟩, by simp⟩
    · rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
      exact fun heq => hj (congrFun heq 0)
    · intro t i hi
      by_cases hAi : A 0 i = 0
      · have heq : col A i = 0 := by
          funext k
          have hk : k = 0 := Subsingleton.elim _ _
          simpa [hk] using hAi
        rw [heq]; exact Submodule.zero_mem _
      · have hji : j ≤ i := Finset.min'_le J i (by simp [J, hAi])
        have hjt : j.val < t := lt_of_le_of_lt hji hi
        have hmem : col A j ∈ Submodule.span K (col A '' (cut {j} t : Set (Fin n))) :=
          Submodule.subset_span ⟨j, by simp [cut, hjt], rfl⟩
        have heq : (A 0 i / A 0 j) • col A j = col A i := by
          funext k
          have hk : k = 0 := Subsingleton.elim _ _
          subst k
          exact div_mul_cancel₀ _ hj
        exact heq ▸ Submodule.smul_mem _ _ hmem
  · refine ⟨∅, ⟨by simp, ?_⟩, by simp⟩
    intro t i _
    have hiz : A 0 i = 0 := by
      by_contra hn
      exact hJ ⟨i, by simp [J, hn]⟩
    have heq : col A i = 0 := by
      funext k
      have hk : k = 0 := Subsingleton.elim _ _
      simpa [hk] using hiz
    rw [heq]; exact Submodule.zero_mem _

theorem selected_transform {m z : ℕ}
    (U : Matrix (Fin m) (Fin n) K) (V : Matrix (Fin z) (Fin n) K)
    {S : Finset (Fin n)} (h : Basis (K := K) (col U) S) :
    ∃ L : (Fin m → K) →ₗ[K] (Fin z → K), ∀ j ∈ S, col V j = L (col U j) := by
  classical
  let e : Fin S.card ≃ (S : Set (Fin n)) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let p : Fin S.card → Fin n := Subtype.val ∘ e
  have hi : LinearIndependent K (col U ∘ p) := h.indep.comp e e.injective
  obtain ⟨ρ, _, hd⟩ := has_pivot_rows U p hi
  refine ⟨transform U V ρ p, ?_⟩
  intro j hj
  let ix : Fin S.card := e.symm ⟨j, hj⟩
  have he : p ix = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
  rw [← he]
  exact (transform_agrees U V ρ p hd ix).symm

/-- The padded row heights in the power-of-two elimination tree. -/
def height : ℕ → ℕ
  | 0 => 1
  | h+1 => height h + height h

theorem height_eq (h : ℕ) : height h = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [height, ih, pow_succ, Nat.mul_two]

/-- The mathematical recursive control, not an implementation of its
pivot selection or of its arithmetic on Word-RAM memory. -/
inductive Plan : (h : ℕ) → Matrix (Fin (height h)) (Fin n) K → Finset (Fin n) → Prop
  | leaf {A : Matrix (Fin 1) (Fin n) K} {S : Finset (Fin n)} :
    Basis (K := K) (col A) S → S.card ≤ 1 → Plan 0 A S
  | node {h : ℕ} {A : Matrix (Fin (height h + height h)) (Fin n) K}
      {S T : Finset (Fin n)} (L : (Fin (height h) → K) →ₗ[K] (Fin (height h) → K)) :
    Plan h (top A) S →
    (∀ i ∈ S, col (bottom A) i = L (col (top A) i)) →
    Plan h (Matrix.of fun i e => lower (col (top A)) (col (bottom A)) L e i) T →
    Plan (h+1) A (S ∪ T)

theorem Plan.correct {h : ℕ} {A : Matrix (Fin (height h)) (Fin n) K} {S : Finset (Fin n)}
    (hP : Plan h A S) : Basis (K := K) (col A) S := by
  induction hP with
  | leaf hb _ => exact hb
  | node L _ hp _ hleft hright => exact Basis.combine_rows _ L hp hleft hright

theorem Plan.exists_plan (h : ℕ) (A : Matrix (Fin (height h)) (Fin n) K) :
    ∃ S, Plan h A S := by
  induction h with
  | zero =>
    obtain ⟨S, hb, hc⟩ := row_leaf A
    exact ⟨S, Plan.leaf hb hc⟩
  | succ h ih =>
    obtain ⟨S, hS⟩ := ih (top A)
    obtain ⟨L, hL⟩ := selected_transform (top A) (bottom A) hS.correct
    obtain ⟨T, hT⟩ := ih (Matrix.of fun i e => lower (col (top A)) (col (bottom A)) L e i)
    exact ⟨S ∪ T, Plan.node L hS hL hT⟩

section Tensor

variable {r h : ℕ}

def padTensor (_hr : r*r ≤ height h) :
    (Fin r × Fin r → K) →ₗ[K] (Fin (height h) → K) where
  toFun x i := if hi : i.val < r*r then x (finProdFinEquiv.symm ⟨i.val, hi⟩) else 0
  map_add' x y := by
    funext i
    by_cases hi : i.val < r*r <;> simp [hi]
  map_smul' c x := by
    funext i
    by_cases hi : i.val < r*r <;> simp [hi]

theorem padTensor_injective (hr : r*r ≤ height h) :
    Function.Injective (padTensor (K := K) hr) := by
  intro x y heq
  funext p
  let j := finProdFinEquiv p
  have h := congrFun heq (Fin.castLE hr j)
  change (if hi : j.val < r*r then x (finProdFinEquiv.symm ⟨j.val, hi⟩) else 0) =
    (if hi : j.val < r*r then y (finProdFinEquiv.symm ⟨j.val, hi⟩) else 0) at h
  simp only [dite_eq_left j.isLt] at h
  change x (finProdFinEquiv.symm j) = y (finProdFinEquiv.symm j) at h
  simpa only [j, Equiv.symm_apply_apply] using h

def paddedInput (A B : Matrix (Fin r) (Fin n) K) (hr : r*r ≤ height h) :
    Matrix (Fin (height h)) (Fin n) K :=
  Matrix.of fun i e => padTensor hr (productColumn A B e) i

theorem Plan.tensor (A B : Matrix (Fin r) (Fin n) K) (w : Fin n → Int)
    (hw : Antitone w) (hr : r*r ≤ height h) :
    ∃ S, Plan h (paddedInput A B hr) S ∧ ReplacementProfile A B w S ∧ S.card ≤ r^2 := by
  obtain ⟨S, hp⟩ := Plan.exists_plan h (paddedInput A B hr)
  have hb : Basis (K := K) (productColumn A B) S :=
    hp.correct.pull_linear (padTensor hr) (padTensor_injective hr)
  refine ⟨S, hp, hb.replacement A B w hw, ?_⟩
  have hc := LinearIndependent.fintype_card_le_finrank hb.indep
  simpa [Module.finrank_fintype_fun_eq_card, pow_two] using hc

end Tensor

end WMI.TensorPrune.Order

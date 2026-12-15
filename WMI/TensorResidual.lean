import WMI.TensorProfile
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-! One block elimination step for the ordered tensor profile. The
lemma is for every prefix with the same residual transform; it does not
construct the transform or recursively run the elimination. -/
namespace WMI.TensorPrune.Residual

open scoped BigOperators

variable {K P Q E : Type} [Field K]
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

def column (U : E → P) (V : E → Q) (e : E) : P × Q := (U e, V e)
def lower (U : E → P) (V : E → Q) (L : P →ₗ[K] Q) (e : E) : Q := V e - L (U e)

def lift (L : P →ₗ[K] Q) : P →ₗ[K] (P × Q) := LinearMap.id.prod L

theorem split_span (U : E → P) (V : E → Q) (L : P →ₗ[K] Q)
    {J S : Set E} (hs : S ⊆ J)
    (hp : ∀ e ∈ S, V e = L (U e))
    (hspan : ∀ e ∈ J, U e ∈ Submodule.span K (U '' S)) :
    Submodule.span K (column U V '' J) =
      Submodule.span K (column U V '' S) ⊔
      (Submodule.span K (lower U V L '' J)).map (LinearMap.inr K P Q) := by
  let A := Submodule.span K (column U V '' S)
  let B := Submodule.span K (column U V '' J)
  let I := LinearMap.inr K P Q
  have hS : A ≤ B := Submodule.span_mono (Set.image_mono hs)
  have hLift (e : E) (he : e ∈ J) : lift L (U e) ∈ A := by
    have h := Submodule.apply_mem_span_image_of_mem_span (lift L) (hspan e he)
    rw [Set.image_image] at h
    apply Submodule.span_mono _ h
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp [lift, column, hp a ha]⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    have h₀ := (show A ≤ A ⊔ (Submodule.span K (lower U V L '' J)).map I from le_sup_left)
      (hLift e he)
    have h₁ := (show (Submodule.span K (lower U V L '' J)).map I ≤
      A ⊔ (Submodule.span K (lower U V L '' J)).map I from le_sup_right)
      (Submodule.mem_map_of_mem (f := I) (Submodule.subset_span ⟨e, he, rfl⟩))
    have h := Submodule.add_mem _ h₀ h₁
    have eq : lift L (U e) + I (lower U V L e) = column U V e := by
      ext <;> simp [lift, I, lower, column, add_sub_cancel]
    exact eq ▸ h
  · apply sup_le hS
    rw [← Submodule.span_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, ⟨e, he, rfl⟩, rfl⟩
    have h₀ : column U V e ∈ B := Submodule.subset_span ⟨e, he, rfl⟩
    have h := Submodule.sub_mem B h₀ (hS (hLift e he))
    have eq : column U V e - lift L (U e) = I (lower U V L e) := by
      ext <;> simp [lift, I, lower, column]
    exact eq ▸ h

theorem prefix_rank [FiniteDimensional K P] [FiniteDimensional K Q]
    {E : Type} [DecidableEq E] (U : E → P) (V : E → Q) (L : P →ₗ[K] Q)
    {J S : Finset E} (hs : S ⊆ J)
    (hp : ∀ e ∈ S, V e = L (U e))
    (hspan : ∀ e ∈ J, U e ∈ Submodule.span K (U '' (S : Set E)))
    (hi : LinearIndepOn K U (S : Set E)) :
    Module.finrank K (Submodule.span K (column U V '' (J : Set E))) =
      S.card + Module.finrank K (Submodule.span K (lower U V L '' (J : Set E))) := by
  classical
  let A := Submodule.span K (column U V '' (S : Set E))
  let T := Submodule.span K (lower U V L '' (J : Set E))
  let I := LinearMap.inr K P Q
  let G := lift L
  let Uₛ := Submodule.span K (U '' (S : Set E))
  have spanA : Uₛ.map G = A := by
    change (Submodule.span K (U '' (S : Set E))).map G = _
    rw [← Submodule.span_image, Set.image_image]
    congr 1
    apply Set.image_congr
    intro a ha
    simp [G, lift, column, hp a ha]
  have injG : Function.Injective G := fun _ _ h => congrArg Prod.fst h
  have dimU : Module.finrank K Uₛ = S.card := by
    change Module.finrank K (Submodule.span K (U '' (S : Set E))) = _
    rw [← Set.range_domRestrict]
    change Module.finrank K (Submodule.span K (Set.range (fun a : (S : Set E) => U a))) = S.card
    rw [finrank_span_eq_card hi]
    simp
  have dimA : Module.finrank K A = S.card := by
    rw [← spanA, ← (Uₛ.equivMapOfInjective G injG).finrank_eq]
    exact dimU
  have dimT : Module.finrank K (T.map I) = Module.finrank K T :=
    (T.equivMapOfInjective I ((show Function.Injective I from LinearMap.inr_injective))).finrank_eq.symm
  have hdis : A ⊓ T.map I = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have h₀ : x ∈ Uₛ.map G := spanA.symm ▸ hx.1
    obtain ⟨p, _, hp'⟩ := Submodule.mem_map.mp h₀
    obtain ⟨q, _, hq'⟩ := Submodule.mem_map.mp hx.2
    change x = 0
    have hz : p = 0 := congrArg Prod.fst (hp'.trans hq'.symm)
    rw [← hp', hz, map_zero]
  rw [split_span U V L hs hp hspan]
  change Module.finrank K (A ⊔ T.map I : Submodule K (P × Q)) = _
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (T.map I)
  rw [hdis, finrank_bot, add_zero, dimA, dimT] at hsum
  exact hsum

/-- The union of the top prefix basis and the residual prefix basis
is a basis of the original prefix. Applying this for every prefix proves
the divide-and-conquer output profile, since all prefixes use the same L. -/
theorem union_basis [FiniteDimensional K P] [FiniteDimensional K Q]
    {E : Type} [DecidableEq E] (U : E → P) (V : E → Q) (L : P →ₗ[K] Q)
    {J S T : Finset E} (hs : S ⊆ J) (ht : T ⊆ J)
    (hp : ∀ e ∈ S, V e = L (U e))
    (hspan : ∀ e ∈ J, U e ∈ Submodule.span K (U '' (S : Set E)))
    (hres : ∀ e ∈ J, lower U V L e ∈
      Submodule.span K (lower U V L '' (T : Set E)))
    (hi : LinearIndepOn K U (S : Set E))
    (hj : LinearIndepOn K (lower U V L) (T : Set E)) :
    LinearIndepOn K (column U V) (↑(S ∪ T) : Set E) ∧
      Submodule.span K (column U V '' (↑(S ∪ T) : Set E)) =
        Submodule.span K (column U V '' (J : Set E)) := by
  classical
  have hST : S ∪ T ⊆ J := Finset.union_subset hs ht
  have hS : S ⊆ S ∪ T := Finset.subset_union_left
  have hT : T ⊆ S ∪ T := Finset.subset_union_right
  have hdis : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro e he hte
    have hn := hj.ne_zero hte
    apply hn
    change V e - L (U e) = 0
    rw [hp e he, sub_self]
  have hrank {X : Finset E} (hx₁ : T ⊆ X) (hx₂ : X ⊆ J) :
      Module.finrank K (Submodule.span K (lower U V L '' (X : Set E))) = T.card := by
    have heq : Submodule.span K (lower U V L '' (X : Set E)) =
        Submodule.span K (lower U V L '' (T : Set E)) := by
      apply le_antisymm _ (Submodule.span_mono (Set.image_mono hx₁))
      apply Submodule.span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      exact hres e (hx₂ he)
    rw [heq, ← Set.range_domRestrict]
    change Module.finrank K (Submodule.span K (Set.range (fun e : (T : Set E) => lower U V L e))) = _
    rw [finrank_span_eq_card hj]
    simp
  have hfull := prefix_rank U V L hs hp hspan hi
  have hsel := prefix_rank U V L hS hp (fun e he => hspan e (hST he)) hi
  rw [hrank (X := J) ht (fun _ he => he)] at hfull
  rw [hrank (X := S ∪ T) hT hST] at hsel
  constructor
  · unfold LinearIndepOn
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank]
    have er : (Set.range (fun e : (↑(S ∪ T) : Set E) => column U V e)) =
        column U V '' (↑(S ∪ T) : Set E) := by
      change Set.range ((↑(S ∪ T) : Set E).domRestrict (column U V)) = _
      exact Set.range_domRestrict _ _
    rw [er, hsel]
    simpa using Finset.card_union_of_disjoint hdis
  · apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hST))
    rw [hfull, hsel]

section Matrix

open Matrix
variable {m z a : ℕ} {E' : Type}

def projection (ρ : Fin a → Fin m) : (Fin m → K) →ₗ[K] (Fin a → K) where
  toFun x := x ∘ ρ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def minorBlock (U : Matrix (Fin m) E' K) (ρ : Fin a → Fin m) (p : Fin a → E') :
    Matrix (Fin a) (Fin a) K :=
  U.submatrix ρ p

noncomputable def transform (U : Matrix (Fin m) E' K) (V : Matrix (Fin z) E' K)
    (ρ : Fin a → Fin m) (p : Fin a → E') :
    (Fin m → K) →ₗ[K] (Fin z → K) :=
  ((V.submatrix id p * (minorBlock U ρ p)⁻¹).mulVecLin).comp (projection ρ)

theorem transform_agrees (U : Matrix (Fin m) E' K) (V : Matrix (Fin z) E' K)
    (ρ : Fin a → Fin m) (p : Fin a → E')
    (h : (minorBlock U ρ p).det ≠ 0) (j : Fin a) :
    transform U V ρ p (fun i => U i (p j)) = fun i => V i (p j) := by
  let M := minorBlock U ρ p
  let B := V.submatrix id p
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  change (B * M⁻¹) *ᵥ (fun i => U (ρ i) (p j)) = _
  have hcol : (fun i => U (ρ i) (p j)) = M *ᵥ Pi.single j 1 := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hcol, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu,
    Matrix.mul_one, Matrix.mulVec_single_one]
  rfl

theorem has_pivot_rows (U : Matrix (Fin m) E' K) (p : Fin a → E')
    (h : LinearIndependent K (fun j : Fin a => fun i : Fin m => U i (p j))) :
    ∃ ρ : Fin a → Fin m, Function.Injective ρ ∧ (minorBlock U ρ p).det ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin a) K := U.submatrix id p
  have hCol : LinearIndependent K A.col := h
  have hRank : A.rank = a := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hCol, Fintype.card_fin]
  obtain ⟨ι, ix, hix, hspan, hind⟩ := exists_linearIndependent' K A.row
  let hfin : Finite ι := Finite.of_injective ix hix
  let htype : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = a := by
    rw [← finrank_span_eq_card hind, hspan, ← Matrix.rank_eq_finrank_span_row]
    exact hRank
  let e : Fin a ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let ρ : Fin a → Fin m := ix ∘ e
  refine ⟨ρ, hix.comp e.injective, ?_⟩
  let M := minorBlock U ρ p
  have hM : LinearIndependent K Mᵀ.col := by
    change LinearIndependent K ((A.row ∘ ix) ∘ e)
    exact hind.comp e e.injective
  have hu : IsUnit Mᵀ := Matrix.mulVec_injective_iff_isUnit.mp
    (Matrix.mulVec_injective_iff.mpr hM)
  have hd := isUnit_iff_ne_zero.mp (Mᵀ.isUnit_iff_isUnit_det.mp hu)
  simpa [Matrix.det_transpose] using hd

end Matrix

end WMI.TensorPrune.Residual

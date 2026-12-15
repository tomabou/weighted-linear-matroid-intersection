import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
# Final-price certification for weighted linear matroid intersection

Slots are ordered separately in the two bases. All inequalities use the
maximization convention. The only local comparisons required by the proof
are actual nonzero dictionary entries for columns outside the current basis.
No global maximizing property, basis-exchange matching or LP theorem is an
input. The final decoder returns `none` exactly in the dummy branch.
-/

namespace WMI.GX

variable {E K : Type} [Field K] {r : ℕ}

/-- Select columns in slot order. -/
def cols (D : Matrix (Fin r) E K) (b : Fin r → E) : Matrix (Fin r) (Fin r) K :=
  D.submatrix id b

def CommonBasis (D₀ D₁ : Matrix (Fin r) E K) (b : Fin r → E) : Prop :=
  (cols D₀ b).det ≠ 0 ∧ (cols D₁ b).det ≠ 0

def total (c : E → ℤ) (b : Fin r → E) : ℤ := ∑ i, c (b i)

def Optimal (D₀ D₁ : Matrix (Fin r) E K) (c : E → ℤ) (b : Fin r → E) : Prop :=
  CommonBasis D₀ D₁ b ∧ ∀ q, CommonBasis D₀ D₁ q → total c q ≤ total c b

def Correct (D₀ D₁ : Matrix (Fin r) E K) (c : E → ℤ) : Option (Fin r → E) → Prop
  | none => ¬ ∃ q, CommonBasis D₀ D₁ q
  | some b => Optimal D₀ D₁ c b

theorem CommonBasis.injective {D₀ D₁ : Matrix (Fin r) E K} {b : Fin r → E}
    (h : CommonBasis D₀ D₁ b) : Function.Injective b := by
  intro i j hij
  by_contra hne
  apply h.1
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp only [cols, Matrix.submatrix_apply, hij]

/-- A dictionary is represented by a multiplication identity, not an
oracle inverse. Basic columns are included in the permanent table. -/
structure Dictionary (D : Matrix (Fin r) E K) (b : Fin r → E)
    (A : Matrix (Fin r) E K) : Prop where
  basis : (cols D b).det ≠ 0
  represents : cols D b * A = D
  basic : cols A b = 1

def Dominates (A : Matrix (Fin r) E K) (b : Fin r → E) (x : E → ℤ) : Prop :=
  ∀ i e, (∀ j, b j ≠ e) → A i e ≠ 0 → x e ≤ x (b i)

variable {D A : Matrix (Fin r) E K} {b q : Fin r → E} {x : E → ℤ}

theorem Dictionary.dominates_all (h : Dictionary D b A) (hd : Dominates A b x)
    (i : Fin r) (e : E) (hne : A i e ≠ 0) : x e ≤ x (b i) := by
  by_cases he : ∃ j, b j = e
  · obtain ⟨j, rfl⟩ := he
    have hv : A i (b j) = if i = j then 1 else 0 :=
      (congrArg (fun M : Matrix (Fin r) (Fin r) K => M i j) h.basic).trans
        Matrix.one_apply
    by_cases hij : i = j
    · subst j; exact le_rfl
    · exact False.elim (hne (hv.trans (ite_eq_right hij)))
  · exact hd i e (fun j hj => he ⟨j, hj⟩) hne

theorem Dictionary.coordinates (h : Dictionary D b A) (q : Fin r → E) :
    cols D b * cols A q = cols D q := by
  have hx := Matrix.submatrix_mul (cols D b) A id id q Function.bijective_id
  rw [h.represents, Matrix.submatrix_id_id] at hx
  exact hx.symm

/-- A supported transversal is extracted from the determinant expansion.
This argument also applies over small finite fields with cancellation. -/
theorem supported_perm {M : Matrix (Fin r) (Fin r) K} (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, M (σ i) i ≠ 0 := by
  rw [Matrix.det_apply] at h
  obtain ⟨σ, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, fun i hi => hs ?_⟩
  have hz : ∏ j, M (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hz, smul_zero]

theorem Dictionary.transversal (h : Dictionary D b A) (hq : (cols D q).det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, A (σ i) (q i) ≠ 0 := by
  rw [← h.coordinates q, Matrix.det_mul] at hq
  exact supported_perm (M := cols A q) (right_ne_zero_of_mul hq)

theorem Dictionary.max_price (h : Dictionary D b A) (hd : Dominates A b x)
    (hq : (cols D q).det ≠ 0) : total x q ≤ total x b := by
  obtain ⟨σ, hs⟩ := h.transversal hq
  calc
    total x q ≤ ∑ i, x (b (σ i)) :=
      Finset.sum_le_sum (fun i _ => h.dominates_all hd _ _ (hs i))
    _ = total x b := Equiv.sum_comp σ (fun j => x (b j))

def scaled (r : ℕ) (c : E → ℤ) (e : E) : ℤ := ((r : ℤ) + 1) * c e

/-- The concrete terminal data. Orders of left/right slots can differ. -/
structure Terminal (D₀ D₁ : Matrix (Fin r) E K) (c : E → ℤ) (b : Fin r → E) where
  A₀ : Matrix (Fin r) E K
  A₁ : Matrix (Fin r) E K
  b₁ : Fin r → E
  σ : Equiv.Perm (Fin r)
  slots : ∀ i, b₁ i = b (σ i)
  x₀ : E → ℤ
  x₁ : E → ℤ
  left : Dictionary D₀ b A₀
  right : Dictionary D₁ b₁ A₁
  dom₀ : Dominates A₀ b x₀
  dom₁ : Dominates A₁ b₁ x₁
  lower : ∀ e, scaled r c e - 1 ≤ x₀ e + x₁ e
  equal : ∀ i, x₀ (b i) + x₁ (b i) = scaled r c (b i)

variable {D₀ D₁ : Matrix (Fin r) E K} {c : E → ℤ}

theorem Terminal.common (t : Terminal D₀ D₁ c b) : CommonBasis D₀ D₁ b := by
  refine ⟨t.left.basis, ?_⟩
  have hr : cols D₁ t.b₁ = (cols D₁ b).submatrix id t.σ := by
    ext i j
    simp only [cols, Matrix.submatrix_apply, id_eq, t.slots]
  intro h
  apply t.right.basis
  rw [hr, Matrix.det_permute', h, mul_zero]

theorem Terminal.gap (t : Terminal D₀ D₁ c b) (hq : CommonBasis D₀ D₁ q) :
    ((r : ℤ) + 1) * total c q - r ≤ ((r : ℤ) + 1) * total c b := by
  have hl := t.left.max_price t.dom₀ hq.1
  have hr := t.right.max_price t.dom₁ hq.2
  have hp : total t.x₁ t.b₁ = total t.x₁ b := by
    simp only [total, t.slots]
    exact Equiv.sum_comp t.σ (fun j => t.x₁ (b j))
  rw [hp] at hr
  have hu : total t.x₀ b + total t.x₁ b = ((r : ℤ) + 1) * total c b := by
    simp only [total, ← Finset.sum_add_distrib, t.equal, scaled, Finset.mul_sum]
  rw [← hu]
  apply le_trans _ (add_le_add hl hr)
  have hg := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t.lower (q i))
  simpa [scaled, total, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum] using hg

/-- Integrality closes the one-unit-per-pair slack exactly, even for
negative weights and ties. -/
theorem close_gap {a z : ℤ}
    (h : ((r : ℤ) + 1) * a - r ≤ ((r : ℤ) + 1) * z) : a ≤ z := by
  by_contra hz
  have hstep : z + 1 ≤ a := by omega
  have hm := Int.mul_le_mul_of_nonneg_left hstep (show 0 ≤ (r : ℤ) + 1 by omega)
  rw [mul_add, mul_one] at hm
  omega

theorem Terminal.optimal (t : Terminal D₀ D₁ c b) : Optimal D₀ D₁ c b :=
  ⟨t.common, fun _ hq => close_gap (t.gap hq)⟩

/-- Paired identity padding. -/
def pad (D : Matrix (Fin r) E K) : Matrix (Fin r) (E ⊕ Fin r) K :=
  Matrix.of fun i e => Sum.elim (D i) ((1 : Matrix (Fin r) (Fin r) K) i) e

def penalty (c : E → ℤ) (W : ℤ) (r : ℕ) : E ⊕ Fin r → ℤ :=
  Sum.elim c (fun _ => -(2 * (r : ℤ) * W + 1))

theorem pad.initial (D : Matrix (Fin r) E K) :
    Dictionary (pad D) Sum.inr (pad D) := by
  have hi : cols (pad D) Sum.inr = 1 := by ext i j; rfl
  exact ⟨by rw [hi, Matrix.det_one]; exact one_ne_zero,
    by rw [hi, Matrix.one_mul], hi⟩

def decode (p : Fin r → E ⊕ Fin r) : Option (Fin r → E) :=
  if h : ∀ i, (p i).isLeft = true then some (fun i => (p i).getLeft (h i)) else none

theorem dummy_loss {W : ℤ} (hW : 0 ≤ W) (hc : ∀ e, -W ≤ c e ∧ c e ≤ W)
    {p : Fin r → E ⊕ Fin r} {i j : Fin r} (hd : p i = Sum.inr j) (q : Fin r → E) :
    total (penalty c W r) p < total c q := by
  have hr : 0 ≤ (r : ℤ) * W := mul_nonneg (Int.natCast_nonneg r) hW
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ W - penalty c W r (p k) := by
    intro k _
    cases p k with
    | inl e => exact sub_nonneg.mpr (hc e).2
    | inr _ =>
      change 0 ≤ W - -(2 * (r : ℤ) * W + 1)
      linarith
  have hu := Finset.single_le_sum hnonneg (Finset.mem_univ i)
  rw [hd, Finset.sum_sub_distrib] at hu
  change W - -(2 * (r : ℤ) * W + 1) ≤ (∑ _ : Fin r, W) - total (penalty c W r) p at hu
  have hl : (∑ _ : Fin r, -W) ≤ total c q :=
    Finset.sum_le_sum (fun k _ => (hc (q k)).1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu hl
  linarith

/-- Removal of the padding proves either genuine optimality or
infeasibility. It is not an extension assertion for partial common sets. -/
theorem Optimal.decode {W : ℤ} (hW : 0 ≤ W) (hc : ∀ e, -W ≤ c e ∧ c e ≤ W)
    {p : Fin r → E ⊕ Fin r}
    (h : Optimal (pad D₀) (pad D₁) (penalty c W r) p) :
    Correct D₀ D₁ c (GX.decode p) := by
  have hlift : ∀ q, CommonBasis D₀ D₁ q →
      total c q ≤ total (penalty c W r) p := by
    intro q hq
    exact h.2 (fun i => Sum.inl (q i)) hq
  unfold GX.decode
  split
  next hall =>
    let s : Fin r → E := fun i => (p i).getLeft (hall i)
    have hs : p = fun i => Sum.inl (s i) :=
      funext (fun i => (Sum.inl_getLeft (p i) (hall i)).symm)
    rw [hs] at h hlift
    exact ⟨h.1, hlift⟩
  next hn =>
    rintro ⟨q,hq⟩
    apply hn
    intro i
    cases hi : p i with
    | inl => rfl
    | inr => exact False.elim ((not_lt_of_ge (hlift q hq)) (dummy_loss hW hc hi q))

theorem Terminal.decode {W : ℤ} (hW : 0 ≤ W) (hc : ∀ e, -W ≤ c e ∧ c e ≤ W)
    {p : Fin r → E ⊕ Fin r}
    (t : Terminal (pad D₀) (pad D₁) (penalty c W r) p) :
    Correct D₀ D₁ c (GX.decode p) :=
  Optimal.decode hW hc t.optimal

end WMI.GX


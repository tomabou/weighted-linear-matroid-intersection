import WMI.GXCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact all-column update used by the buffered dictionary

The all-column table keeps a slot for each original column, including the
current basic ones. Updating the table by the rank-one formula below
without a separate column exchange is therefore essential.
-/

namespace WMI.GX

variable {E K : Type} [Field K] {r : ℕ}
variable {D A : Matrix (Fin r) E K} {b : Fin r → E} {i : Fin r} {e : E}

/-- The actual stored outer-product update: u = (unit_i - A[:,e])/a,
v = A[i,:]. No entry except the snapshot A is read by this formula. -/
def pivot (A : Matrix (Fin r) E K) (i : Fin r) (e : E) : Matrix (Fin r) E K :=
  Matrix.of fun j f =>
    A j f + (((if j = i then 1 else 0) - A j e) / A i e) * A i f

theorem pivot_row (ha : A i e ≠ 0) (f : E) : pivot A i e i f = A i f / A i e := by
  simp only [pivot, Matrix.of_apply, ite_true]
  field_simp
  ring

theorem pivot_other (hji : j ≠ i) (f : E) :
    pivot A i e j f = A j f - A j e * A i f / A i e := by
  simp only [pivot, Matrix.of_apply, ite_eq_right hji]
  ring

theorem pivot_enter (ha : A i e ≠ 0) (j : Fin r) :
    pivot A i e j e = if j = i then 1 else 0 := by
  simp only [pivot, Matrix.of_apply, div_mul_cancel₀ _ ha]
  ring

theorem Dictionary.basic_entry (h : Dictionary D b A) (j k : Fin r) :
    A j (b k) = if j = k then 1 else 0 :=
  (congrArg (fun M : Matrix (Fin r) (Fin r) K => M j k) h.basic).trans Matrix.one_apply

theorem Dictionary.pivot_columns (h : Dictionary D b A) (ha : A i e ≠ 0) :
    cols (pivot A i e) (Function.update b i e) = 1 := by
  ext j k
  rw [Matrix.one_apply]
  change pivot A i e j (Function.update b i e k) = _
  by_cases hk : k = i
  · subst k
    rw [Function.update_self, pivot_enter ha]
  · rw [Function.update_of_ne hk]
    simp only [pivot, Matrix.of_apply, h.basic_entry, ite_eq_right (Ne.symm hk),
      mul_zero, add_zero]

/-- The transition matrix is identity with column i replaced. -/
theorem Dictionary.pivot_change (h : Dictionary D b A) (ha : A i e ≠ 0) :
    cols A (Function.update b i e) * pivot A i e = A := by
  have hu (j k : Fin r) :
      cols A (Function.update b i e) j k = (if j = k then 1 else 0) +
        (if k = i then A j e - (if j = i then 1 else 0) else 0) := by
    change A j (Function.update b i e k) = _
    by_cases hk : k = i
    · subst k
      rw [Function.update_self, ite_eq_left rfl]
      ring
    · rw [Function.update_of_ne hk, h.basic_entry, ite_eq_right hk, add_zero]
  ext j f
  simp only [Matrix.mul_apply, hu, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [pivot_row ha]
  simp only [pivot, Matrix.of_apply]
  ring

/-- Starting with a valid dictionary and a nonzero coefficient, an actual
rank-one update produces a valid dictionary for the new ordered basis. -/
theorem Dictionary.exchange (h : Dictionary D b A) (ha : A i e ≠ 0) :
    Dictionary D (Function.update b i e) (pivot A i e) := by
  have hc := h.pivot_change ha
  have hsub := Matrix.submatrix_mul (cols A (Function.update b i e))
    (pivot A i e) id id b Function.bijective_id
  rw [hc, Matrix.submatrix_id_id] at hsub
  change cols A b = cols A (Function.update b i e) * cols (pivot A i e) b at hsub
  rw [h.basic] at hsub
  have hdet : (cols A (Function.update b i e)).det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hsub
    rw [Matrix.det_one, Matrix.det_mul, hz, zero_mul] at he
    exact one_ne_zero he
  refine ⟨?_, ?_, h.pivot_columns ha⟩
  · rw [← h.coordinates (Function.update b i e), Matrix.det_mul]
    exact mul_ne_zero h.basis hdet
  · rw [← h.coordinates (Function.update b i e), Matrix.mul_assoc, hc, h.represents]

/-- Double appends parallel singleton labels and occupies their slots.
No numeric dictionary coordinate changes on permanent columns. -/
def copyCols (D : Matrix (Fin r) E K) (b : Fin r → E) :
    Matrix (Fin r) (E ⊕ Fin r) K :=
  Matrix.of fun i f => Sum.elim (D i) (fun j => D i (b j)) f

theorem Dictionary.double (h : Dictionary D b A) :
    Dictionary (copyCols D b) Sum.inr (pad A) := by
  refine ⟨h.basis, ?_, (pad.initial A).basic⟩
  change cols D b * pad A = copyCols D b
  ext j f
  cases f with
  | inl k => exact congrArg (fun M : Matrix (Fin r) E K => M j k) h.represents
  | inr k =>
    exact congrArg (fun M : Matrix (Fin r) (Fin r) K => M j k) (Matrix.mul_one (cols D b))

theorem Dictionary.double_dom (h : Dictionary D b A) {x : E → ℤ} (hd : Dominates A b x) :
    Dominates (pad A) Sum.inr
      (Sum.elim (fun e => 2 * x e + 1) (fun j => 2 * x (b j) + 1)) := by
  intro j f hf hne
  cases f with
  | inl k =>
    have hv := h.dominates_all hd j k hne
    change 2 * x k + 1 ≤ 2 * x (b j) + 1
    omega
  | inr k => exact False.elim (hf k rfl)

end WMI.GX


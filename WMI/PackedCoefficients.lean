import WMI.PackedTransform
import WMI.PackedDigits
import Mathlib.Data.List.OfFn

/-! # Fixed emitted coefficient tables coincide with the tensor transforms -/
namespace WMI.Packed.Coeff
open WMI.Packed.Form WMI.Packed.Tensor

variable {F : Type} {q p k i j r : ℕ}

/-- Coefficient offsets are literals for the interpreter, not a
matrix-size-dependent advice tape. -/
def table (code : F ≃ Fin q) (C : Fin p → Fin k → F) : List (List ℕ) :=
  List.ofFn fun x => List.ofFn fun y => (code (C x y)).val

variable [CommSemiring F]

def decode (code : F ≃ Fin q) (x : ℕ) : F :=
  if h : x < q then code.symm ⟨x,h⟩ else 0

@[simp] theorem decode_code (code : F ≃ Fin q) (x : F) :
    decode code (code x).val = x := by
  rw [decode,dite_eq_left (code x).isLt]
  exact code.symm_apply_apply x

omit [CommSemiring F] in
@[simp] theorem table_length (code : F ≃ Fin q) (C : Fin p → Fin k → F) :
    (table code C).length = p := by simp [table]

omit [CommSemiring F] in
theorem row_length (code : F ≃ Fin q) (C : Fin p → Fin k → F) (row : List ℕ)
    (h : row ∈ table code C) : row.length = k := by
  obtain ⟨x,rfl⟩ := List.mem_ofFn.mp h
  simp

omit [CommSemiring F] in
theorem bound (code : F ≃ Fin q) (C : Fin p → Fin k → F) (row : List ℕ)
    (h : row ∈ table code C) (x : ℕ) (hx : x ∈ row) : x < q := by
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp h
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hx
  exact (code _).isLt

omit [CommSemiring F] in
theorem row (code : F ≃ Fin q) (C : Fin p → Fin k → F) (x : Fin p) :
    (table code C).get (Fin.cast (table_length code C).symm x) =
      List.ofFn fun y => (code (C x y)).val := by
  simp only [table,List.get_ofFn]
  congr 2

private theorem dot_row (code : F ≃ Fin q) {n : ℕ} (f : Fin k → F)
    (x : ℕ → Fin n → F) (y : Fin n) :
    dot (decode code) x (fun _ => 0) (List.ofFn fun u => (code (f u)).val) y =
      ∑ u, f u * x u.val y := by
  rw [dot,zero_add,← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  simp only [List.get_ofFn,decode_code]
  apply Finset.sum_equiv (finCongr List.length_ofFn)
  · simp
  · intro a _
    rfl

theorem apply_row (code : F ≃ Fin q) (C : Fin p → Fin k → F) {n : ℕ}
    (x : Fin p) (X : ℕ → Fin n → F) (y : Fin n) :
    dot (decode code) X (fun _ => 0) ((table code C).get (Fin.cast (table_length code C).symm x)) y =
      ∑ u, C x u * X u.val y := by
  rw [row,dot_row]

variable (R : Recipe F i j k r) (code : F ≃ Fin q)

def leftMatrix (l : Fin r) (z : Fin (i*k)) : F := R.a l (finProdFinEquiv.symm z)
def rightMatrix (l : Fin r) (z : Fin (k*j)) : F := R.b l (finProdFinEquiv.symm z)
def outMatrix (z : Fin (i*j)) (l : Fin r) : F := R.c l (finProdFinEquiv.symm z)

theorem left_correct (n : ℕ) (l : Fin r) (a : ℕ → F) (y : Fin ((i*k)^n)) :
    dot (decode code) (fun x z => a (x*(i*k)^n+z.val)) (fun _ => 0)
      ((table code (leftMatrix R)).get (Fin.cast (table_length code _).symm l)) y =
      Digits.left R n l a y.val := by
  rw [apply_row,Digits.left,← Equiv.sum_comp (finProdFinEquiv : Fin i × Fin k ≃ Fin (i*k))]
  simp [leftMatrix]

theorem right_correct (n : ℕ) (l : Fin r) (a : ℕ → F) (y : Fin ((k*j)^n)) :
    dot (decode code) (fun x z => a (x*(k*j)^n+z.val)) (fun _ => 0)
      ((table code (rightMatrix R)).get (Fin.cast (table_length code _).symm l)) y =
      Digits.right R n l a y.val := by
  rw [apply_row,Digits.right,← Equiv.sum_comp (finProdFinEquiv : Fin k × Fin j ≃ Fin (k*j))]
  simp [rightMatrix]

theorem out_correct (n : ℕ) (z : Fin (i*j)) (c : Fin r → ℕ → F) (y : Fin ((i*j)^n)) :
    dot (decode code) (fun x u => if h : x < r then c ⟨x,h⟩ u.val else 0) (fun _ => 0)
      ((table code (outMatrix R)).get (Fin.cast (table_length code _).symm z)) y =
      Digits.out R n c (z.val*(i*j)^n+y.val) := by
  rw [apply_row]
  obtain ⟨z,rfl⟩ := finProdFinEquiv.surjective z
  rw [Digits.out_cell]
  apply Finset.sum_congr rfl
  intro l _
  rw [dite_eq_left l.isLt]
  simp [outMatrix]

end WMI.Packed.Coeff


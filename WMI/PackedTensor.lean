import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# From an exact rank table to recursive rectangular products

The coefficient convention of Rank is definitionally the one used by
OAI.LinearAlgebra.MatrixExponent.Integral.Rank: i,j are output dimensions,
k is the inner dimension. This file does not assume a numerical exponent.
It turns any exact fixed table into a single recursive multiplication
algorithm and counts its prescribed arithmetic operations. Width-uniform
tape generation is a separate question from that arithmetic identity.
-/

namespace WMI.Packed.Tensor

open Finset
variable {F : Type} [CommSemiring F] {i j k r : ℕ}

def Rank (F : Type) [CommSemiring F] (i j k r : ℕ) : Prop :=
  ∃ (a : Fin r → Fin i × Fin k → F) (b : Fin r → Fin k × Fin j → F)
    (c : Fin r → Fin i × Fin j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

structure Recipe (F : Type) [CommSemiring F] (i j k r : ℕ) where
  a : Fin r → Fin i × Fin k → F
  b : Fin r → Fin k × Fin j → F
  c : Fin r → Fin i × Fin j → F
  identity : ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

theorem Rank.recipe (h : Rank F i j k r) : Nonempty (Recipe F i j k r) := by
  obtain ⟨a,b,c,eq⟩ := h
  exact ⟨⟨a,b,c,eq⟩⟩

namespace Recipe

variable (R : Recipe F i j k r)

theorem scalar (A : Fin i × Fin k → F) (B : Fin k × Fin j → F) (u : Fin i) (v : Fin j) :
    ∑ l, R.c l (u,v) * ((∑ x, R.a l x * A x) * ∑ y, R.b l y * B y) =
      ∑ h, A (u,h) * B (h,v) := by
  calc
    _ = ∑ x, ∑ y, (∑ l, R.a l x * R.b l y * R.c l (u,v)) * (A x * B y) := by
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro l _
      ring
    _ = _ := by
      simp [R.identity, Fintype.sum_prod_type, ite_mul, ite_and, sum_ite_irrel]

def tile (a n : ℕ) : Fin a × Fin (a^n) ≃ Fin (a^(n+1)) :=
  finProdFinEquiv.trans (finCongr Nat.pow_succ'.symm)

abbrev Mat (F : Type) (i j n : ℕ) := Matrix (Fin (i^n)) (Fin (j^n)) F

def left (n : ℕ) (l : Fin r) (A : Mat F i k (n+1)) : Mat F i k n :=
  Matrix.of fun u h => ∑ x, R.a l x *
    A (tile i n (x.1,u)) (tile k n (x.2,h))

def right (n : ℕ) (l : Fin r) (B : Mat F k j (n+1)) : Mat F k j n :=
  Matrix.of fun h v => ∑ y, R.b l y *
    B (tile k n (y.1,h)) (tile j n (y.2,v))

def out (n : ℕ) (C : Fin r → Mat F i j n) : Mat F i j (n+1) :=
  Matrix.of fun u v =>
    ∑ l, R.c l ((tile i n).symm u |>.1, (tile j n).symm v |>.1) *
      C l ((tile i n).symm u).2 ((tile j n).symm v).2

theorem combine (n : ℕ) (A : Mat F i k (n+1)) (B : Mat F k j (n+1)) :
    R.out n (fun l => R.left n l A * R.right n l B) = A * B := by
  ext u v
  obtain ⟨⟨u,u'⟩,rfl⟩ := (tile i n).surjective u
  obtain ⟨⟨v,v'⟩,rfl⟩ := (tile j n).surjective v
  simp only [out, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (tile k n), Fintype.sum_prod_type]
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h _
  exact R.scalar
    (fun x => A (tile i n (x.1,u')) (tile k n (x.2,h)))
    (fun y => B (tile k n (y.1,h)) (tile j n (y.2,v'))) u v

def product : (n : ℕ) → Mat F i k n → Mat F k j n → Mat F i j n
  | 0, A, B => Matrix.of fun _ _ => A 0 0 * B 0 0
  | n+1, A, B => R.out n fun l => product n (R.left n l A) (R.right n l B)

theorem correct (n : ℕ) (A : Mat F i k n) (B : Mat F k j n) :
    R.product n A B = A * B := by
  induction n with
  | zero =>
    ext u v
    simp only [product, Matrix.of_apply, Matrix.mul_apply]
    change A 0 0 * B 0 0 = ∑ h : Fin 1, A u h * B h v
    rw [show u = 0 from Fin.eq_zero u, show v = 0 from Fin.eq_zero v]
    simp
    rfl
  | succ n ih =>
    rw [product]
    simp only [ih]
    exact R.combine _ _ _

end Recipe
end WMI.Packed.Tensor

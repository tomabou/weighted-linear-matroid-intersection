import WMI.PackedTensor
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound

/-!
# Exact finite block recipes for the two rectangular products

The source theorem produces a tensor identity over the integers, so neither a
large-field sampling argument nor formal differentiation of field functions is
needed. `Rank F i j k R` means R products of linear forms for matrix sizes
(i × k) and (k × j). The paragraph on uniform scheduling and the compiler
for the recursive trace are separate obligations.
-/

namespace WMI.TensorSeeds

open OAI.LinearAlgebra.MatrixExponent
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
open OAI.LinearAlgebra.MatrixExponent.Integral (Rank witness)

variable {i j k r d e f : ℕ}

/-- Restrict the three coefficient tables to exact dimensions. -/
theorem restrict {F : Type*} [CommRing F] (hi : d ≤ i) (hj : e ≤ j) (hk : f ≤ k)
    (h : Rank F i j k r) : Rank F d e f r := by
  obtain ⟨a, b, c, law⟩ := h
  refine ⟨fun t x => a t (Fin.castLE hi x.1, Fin.castLE hk x.2),
    fun t y => b t (Fin.castLE hk y.1, Fin.castLE hj y.2),
    fun t z => c t (Fin.castLE hi z.1, Fin.castLE hj z.2), ?_⟩
  intro x y z
  rw [law]
  simp only [Fin.castLE_inj]

private theorem side_nat (n t : ℕ) : Integral.side n (t : ℝ) = n^t := by
  rw [Integral.side, Rectangle.side, Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]

/-- Increase the requested block size by scaling exponents, so that the
finite witness is picked at compile time, independently of the input size. -/
theorem seed (a b c : ℕ) (s : ℝ)
    (gap : ∀ t : ℕ, 0 < t →
      U ((t*a:ℕ):ℝ) ((t*b:ℕ):ℝ) ((t*c:ℕ):ℝ) < (t:ℝ) * s)
    (minimum : ℕ) :
    ∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧ Rank ℤ (m^a) (m^b) (m^c) r ∧
      (r:ℝ) < (m:ℝ)^s := by
  let t := minimum+1
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨n, i, j, k, r, hn, hi, hj, hk, hr, hlow⟩ :=
    witness (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (gap t ht)
  rw [side_nat, Nat.pow_mul] at hi hj hk
  have hbig : t < n^t := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn _)
  refine ⟨n^t, r, by omega, by omega, restrict hi hj hk hr, ?_⟩
  rw [Real.rpow_natCast_mul (Nat.cast_nonneg n)] at hlow
  rwa [Nat.cast_pow]

theorem narrow_value (t : ℝ) (ht : 0 < t) : U (t*2) (t*2) t = t*4 := by
  have h : t ≤ min (t*2) (t*2) := le_min (by linarith) (by linarith)
  have hz : (t*2+t*2)*t - t*2*(t*2) = 0 := by ring
  rw [U, ite_eq_left h, benchmark, hz, max_self]
  ring

theorem wide_value (t c : ℝ) (ht : 0 < t) (hc : 1 ≤ c) :
    U t (t*c) t = t * (1+c+1/(4*c)) := by
  have h : t ≤ min t (t*c) := le_min le_rfl (by nlinarith)
  have hz : (t+t*c)*t - t*(t*c) = t^2 := by ring
  have hc' : 0 < c := by linarith
  rw [U, ite_eq_left h, benchmark, hz, max_eq_left (sq_nonneg t)]
  field_simp

/-- Powers of m² have exact square-root inner dimensions. -/
theorem narrow {η : ℝ} (hη : 0 < η) (minimum : ℕ) :
    ∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧ Rank ℤ (m^2) (m^2) m r ∧
      (r:ℝ) < (m:ℝ) ^ (4+η) := by
  suffices hg : ∀ t : ℕ, 0 < t →
      U ((t*2:ℕ):ℝ) ((t*2:ℕ):ℝ) ((t*1:ℕ):ℝ) < (t:ℝ) * (4+η) by
    simpa using seed 2 2 1 (4+η) hg minimum
  intro t ht
  have h : 0 < (t:ℝ) := by exact_mod_cast ht
  push_cast
  rw [mul_one, narrow_value _ h]
  exact mul_lt_mul_of_pos_left (by linarith) h

/-- The wide shape is used only when n is exponentially large in √r. -/
theorem wide {η : ℝ} {C : ℕ} (hc : 0 < C) (hη : 1 / (4 * (C:ℝ)) < η)
    (minimum : ℕ) :
    ∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧ Rank ℤ m (m^C) m r ∧
      (r:ℝ) < (m:ℝ) ^ (1+(C:ℝ)+η) := by
  suffices hg : ∀ t : ℕ, 0 < t →
      U ((t*1:ℕ):ℝ) ((t*C:ℕ):ℝ) ((t*1:ℕ):ℝ) < (t:ℝ) * (1+(C:ℝ)+η) by
    simpa using seed 1 C 1 (1+(C:ℝ)+η) hg minimum
  intro t ht
  have h : 0 < (t:ℝ) := by exact_mod_cast ht
  have hc' : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  push_cast
  rw [mul_one, wide_value _ _ h hc']
  exact mul_lt_mul_of_pos_left (by linarith) h

theorem choose_wide {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 := by
  obtain ⟨C, hc⟩ := exists_nat_gt (1 / η)
  have hp := (div_lt_iff₀ hη).mp hc
  have hc' : 0 < (C:ℝ) := lt_trans (by positivity) hc
  refine ⟨C, by exact_mod_cast hc', ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < 4 * (C:ℝ))]
  linarith

theorem specialize (F : Type*) [CommRing F] (h : Rank ℤ i j k r) : Rank F i j k r :=
  h.map (Int.castRingHom F)

/-- A *single* recipe works for every recursion depth and arbitrary inputs.
The factors are multiplication-compatible even over the two-element field. -/
def Kernel (F : Type) [Field F] (i j k r : ℕ) : Prop :=
  ∃ R : Packed.Tensor.Recipe F i j k r, ∀ (n : ℕ)
    (A : Packed.Tensor.Recipe.Mat F i k n) (B : Packed.Tensor.Recipe.Mat F k j n),
    R.product n A B = A * B

theorem kernel (F : Type) [Field F] (h : Rank ℤ i j k r) : Kernel F i j k r := by
  have ht : Packed.Tensor.Rank F i j k r := specialize F h
  obtain ⟨R⟩ := ht.recipe
  exact ⟨R, R.correct⟩

/-- Both block recipes can be fixed before any data or dimensions are given.
The margin is halved on the wide shape; on the narrow shape the effective
outer base is m², so m^(4+η) = (m²)^(2+η/2). -/
theorem recipes (F : Type) [Field F] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 ∧ ∀ minimum : ℕ,
      (∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧ Kernel F (m^2) (m^2) m r ∧
        (r:ℝ) < (m:ℝ) ^ (4+η)) ∧
      (∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧ Kernel F m (m^C) m r ∧
        (r:ℝ) < (m:ℝ) ^ (1+(C:ℝ)+η/2)) := by
  obtain ⟨C, hc, hw⟩ := choose_wide hη
  refine ⟨C, hc, hw, fun minimum => ?_⟩
  obtain ⟨m₀,r₀,h₀,h₁,t₀,u₀⟩ := narrow hη minimum
  obtain ⟨m₁,r₁,h₂,h₃,t₁,u₁⟩ := wide hc (show 1/(4*(C:ℝ)) < η/2 by linarith) minimum
  exact ⟨⟨m₀,r₀,h₀,h₁,kernel F t₀,u₀⟩, ⟨m₁,r₁,h₂,h₃,kernel F t₁,u₁⟩⟩

end WMI.TensorSeeds

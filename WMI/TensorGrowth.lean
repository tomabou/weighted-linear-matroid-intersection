import WMI.TensorSeeds

/-!
# A scalar arithmetic budget for the fixed tensor recipes

An explicit dense evaluation schedules each row of a linear transform with
one multiplication and one addition per entry, including zero coefficients.
At a nonleaf node there are r recursive child products. The input and output
transforms cost two operations per cell, per child. This models straight-line
arithmetic, not the word instructions to generate or lay out the trace.
-/
namespace WMI.TensorSeeds
open OAI.LinearAlgebra.MatrixExponent.Integral (Rank)

variable {F : Type} [Field F] {i j k r : ℕ}

def work (i j k r : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => r * work i j k r n +
      2 * r * ((i*k)^(n+1) + (j*k)^(n+1) + (i*j)^(n+1))

theorem area (h : Kernel F i j k r) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    max (i*j) (max (i*k) (j*k)) ≤ r := by
  obtain ⟨R,_⟩ := h
  have ht : Rank F i j k r := ⟨R.a, R.b, R.c, R.identity⟩
  exact ht.areas (RingHom.id F) hi hj hk

theorem work_step (ha : max (i*j) (max (i*k) (j*k)) ≤ r) (n : ℕ) :
    work i j k r (n+1) ≤ r * work i j k r n + (6*r^2) * r^n := by
  obtain ⟨h₀,h₁,h₂⟩ := show i*j ≤ r ∧ i*k ≤ r ∧ j*k ≤ r by simpa only [max_le_iff] using ha
  rw [work]
  refine Nat.add_le_add_left ?_ _
  have g := Nat.add_le_add
    (Nat.add_le_add (Nat.pow_le_pow_left h₁ (n+1)) (Nat.pow_le_pow_left h₂ (n+1)))
    (Nat.pow_le_pow_left h₀ (n+1))
  apply (Nat.mul_le_mul_left (2*r) g).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem work_growth (ha : max (i*j) (max (i*k) (j*k)) ≤ r)
    {q : ℝ} (h : (r:ℝ) < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, (work i j k r n : ℝ) ≤ D * q^n := by
  have hp : 0 < q - (r:ℝ) := sub_pos.mpr h
  let D : ℝ := 1 + 6*(r:ℝ)^2 / (q - (r:ℝ))
  have hd : 1 ≤ D := by unfold D; exact le_add_of_nonneg_right (by positivity)
  have hD : (r:ℝ) * D + 6*(r:ℝ)^2 ≤ D * q := by
    have hmul : 6*(r:ℝ)^2 ≤ D * (q - (r:ℝ)) := by
      rw [← div_le_iff₀ hp]
      unfold D
      linarith
    nlinarith
  refine ⟨D, by linarith, ?_⟩
  intro n
  induction n with
  | zero => simpa [work] using hd
  | succ n ih =>
    have step : (work i j k r (n+1) : ℝ) ≤
        (r:ℝ) * (work i j k r n:ℝ) + 6*(r:ℝ)^2 * (r:ℝ)^n := by
      exact_mod_cast work_step ha n
    calc
      _ ≤ _ := step
      _ ≤ (r:ℝ) * (D * q^n) + 6*(r:ℝ)^2 * q^n :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.le _) (by positivity))
      _ = ((r:ℝ) * D + 6*(r:ℝ)^2) * q^n := by ring
      _ ≤ (D * q) * q^n := mul_le_mul_of_nonneg_right hD
          (pow_nonneg (lt_of_le_of_lt (Nat.cast_nonneg r) h).le _)
      _ = D * q^(n+1) := by ring

theorem bounded {m : ℕ} {s : ℝ}
    (hkern : Kernel F i j k r) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hg : (r:ℝ) < (m:ℝ)^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, (work i j k r n : ℝ) ≤ D * ((m:ℝ)^n)^s := by
  obtain ⟨D,hd,h⟩ := work_growth (area hkern hi hj hk) hg
  refine ⟨D,hd,fun n => ?_⟩
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg m), mul_comm (n:ℝ),
      Real.rpow_mul_natCast (Nat.cast_nonneg m)]
  exact h n

/-- Minimal padding to a power costs a constant factor in the outer dimension. -/
theorem pad {m u : ℕ} (hm : 2 ≤ m) (hu : 0 < u) :
    ∃ n : ℕ, u ≤ m^n ∧ m^n < m*u := by
  have h : ∃ n : ℕ, u ≤ m^n :=
    ⟨u, Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hm u)⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  generalize he : Nat.find h = n
  cases n with
  | zero =>
    have := Nat.mul_le_mul hm hu
    rw [Nat.pow_zero]; omega
  | succ n =>
    have he' : n < Nat.find h := he ▸ Nat.lt_succ_self n
    have hlt : m^n < u := Nat.lt_of_not_ge (Nat.find_min h he')
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

def UniformKernel (F : Type) [Field F] (i j k r m : ℕ) (s : ℝ) : Prop :=
  Kernel F i j k r ∧
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ n : ℕ,
      u ≤ m^n ∧ m^n < m*u ∧ (work i j k r n : ℝ) ≤ D * (u:ℝ)^s

theorem uniform {m : ℕ} {s : ℝ}
    (hkern : Kernel F i j k r) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hm : 2 ≤ m) (hs : 0 ≤ s) (hg : (r:ℝ) < (m:ℝ)^s) :
    UniformKernel F i j k r m s := by
  obtain ⟨D,hd,h⟩ := bounded hkern hi hj hk hg
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨hkern, D * (m:ℝ)^s, by positivity, fun u hu => ?_⟩
  obtain ⟨n,h₀,h₁⟩ := pad hm hu
  refine ⟨n, h₀, h₁, (h n).trans ?_⟩
  have hpad : (m:ℝ)^n ≤ (m:ℝ)*u := by exact_mod_cast h₁.le
  rw [mul_assoc, ← Real.mul_rpow hp.le (Nat.cast_nonneg u)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hpad hs) hd.le

/-- Arithmetic part of both fixed block algorithms. The dimension parameter
u is arbitrary; the witnesses do not depend on u. Padded narrow products
have inner dimension m^n, whose square is the outer dimension (m²)^n. -/
theorem accelerated (F : Type) [Field F] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 ∧ ∀ minimum : ℕ,
      (∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧
        UniformKernel F (m^2) (m^2) m r (m^2) (2+η/2)) ∧
      (∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧
        UniformKernel F m (m^C) m r m (1+(C:ℝ)+η/2)) := by
  obtain ⟨C,hc,hw,ht⟩ := recipes F hη
  refine ⟨C,hc,hw,fun minimum => ?_⟩
  obtain ⟨⟨m,r,hm,h₂,hk,hg⟩,⟨v,z,hv,h₃,hl,hg'⟩⟩ := ht minimum
  have mp : 0 < m := by omega
  have vp : 0 < v := by omega
  have hbase : 2 ≤ m^2 := (show 2 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left h₂ _)
  refine ⟨⟨m,r,hm,h₂,uniform hk (by positivity) (by positivity) mp hbase (by positivity) ?_⟩,
    ⟨v,z,hv,h₃,uniform hl vp (by positivity) vp h₃ (by positivity) hg'⟩⟩
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg m),
    show ((2 : ℕ):ℝ) * (2 + η / 2) = 4 + η by push_cast; ring]
  exact hg

end WMI.TensorSeeds

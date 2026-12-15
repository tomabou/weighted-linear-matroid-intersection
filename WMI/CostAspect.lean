import WMI.CostScaling

/-!
# Uniform all-aspect cost arithmetic

The three explicit envelopes below depend on the original input size N,
including after filtering. The parameter q is a fixed polynomial degree for
setup and incomplete packet costs; p is an upper bound for any fixed
logarithmic degree. The scalar branch gets no additive rank polynomial.
The theorem here bounds these expressions, not yet an execution trace.
-/

namespace WMI.Cost
open WMI.RAM
noncomputable section

def L (n : ℕ) : ℝ := logUnit n

theorem L_ge (n : ℕ) : 1 ≤ L n := by
  unfold L logUnit
  push_cast
  simp

theorem L_pos (n : ℕ) : 0 < L n := lt_of_lt_of_le zero_lt_one (L_ge n)

theorem L_log {n : ℕ} (hn : 0 < n) : L n ≤ 5 + 2*Real.log n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ 2 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
  have hp : (2:ℝ)^((n+2).log2) ≤ 3*n := by
    have he : 2^((n+2).log2) ≤ 3*n :=
      (Nat.log2_self_le (by omega)).trans (by omega)
    exact_mod_cast he
  have hm := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at hm
  unfold L logUnit
  push_cast
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (n+2).log2)]

/-- Constants are independent of the dimension, even at n=1. -/
theorem log_power {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → L n ^ p ≤ C * (n:ℝ)^ε := by
  let δ := ε / ((p:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨(5 + 2/δ)^p, by positivity, ?_⟩
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hpow := Real.one_le_rpow hn' hd.le
  have hlog := Real.log_le_self (Real.rpow_nonneg hp.le δ)
  rw [Real.log_rpow hp] at hlog
  have hlog' : Real.log n ≤ (n:ℝ)^δ / δ := (le_div_iff₀ hd).mpr (by linarith)
  have hbase : L n ≤ (5 + 2/δ)*(n:ℝ)^δ := by
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
    linarith [L_log hn]
  have hδ : δ * (p : ℝ) ≤ ε := by
    unfold δ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < p+1)]
    linarith
  refine (pow_le_pow_left₀ (L_pos n).le hbase p).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' hδ) (by positivity)

theorem L_polynomial {n r a : ℕ} (hr : 0 < r) (h : n ≤ r^a) :
    L n ≤ ((a:ℝ)+1) * L r := by
  have he : n + 2 ≤ (r+2)^(a+1) := by
    have h1 := h.trans (Nat.pow_le_pow_left (show r ≤ r+2 by omega) a)
    have h2 := Nat.one_le_pow a (r+2) (by omega)
    rw [pow_succ]
    have h3 := Nat.mul_le_mul_left ((r+2)^a) (show 1 ≤ r by omega)
    nlinarith
  have hp := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := r+2)) (Nat.succ_ne_zero a)
  rw [← Nat.pow_mul, Nat.mul_comm] at hp
  have hz : logUnit n ≤ (a+1)*logUnit r := (Nat.log2_lt (by omega : n+2 ≠ 0)).mpr
    (he.trans_lt hp)
  unfold L
  exact_mod_cast hz

theorem L_middle {N r : ℕ} (hn : 0 < N) (h : N.log2*N.log2 < r) :
    L N ≤ 4 * Real.sqrt r := by
  have he : N+2 < 2^(N.log2+1+2) := by
    rw [pow_add]
    have hp := Nat.lt_log2_self (n := N)
    norm_num
    omega
  have hl : logUnit N ≤ N.log2+1+2 :=
    (Nat.log2_lt (by omega : N+2 ≠ 0)).mpr he
  have hz : L N ≤ (N.log2 : ℝ)+1+2 := by unfold L; exact_mod_cast hl
  have hs : (N.log2 : ℝ) ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by positivity) (by positivity), pow_two]
    exact_mod_cast h.le
  have hr : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast
    (show 1 ≤ r by omega))
  linarith

namespace Aspect
variable {r N p q : ℕ} {η ε : ℝ}

def main (N r : ℕ) (η : ℝ) := (N:ℝ) * (r:ℝ) ^ (3/2+η)

/-- A single envelope for the table setup and rank-polynomial additive
terms, including all K scales on the filtered instance. -/
def aux (N r p q : ℕ) := (N:ℝ) ^ ((1:ℝ)/3) * (r:ℝ)^q * L N ^ p

theorem aux_le {C : ℝ} (hn : 0 < N) (hw : r^(3*q) < N)
    (hp : L N ^ p ≤ C * (N:ℝ)^((1:ℝ)/3)) :
    aux N r p q ≤ C*N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hq : (r:ℝ)^q ≤ (N:ℝ)^((1:ℝ)/3) := by
    have h' : ((r:ℝ)^q)^3 ≤ N := by
      rw [← pow_mul, Nat.mul_comm]
      exact_mod_cast hw.le
    have h'' := Real.rpow_le_rpow (by positivity) h' (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast_mul (by positivity)] at h''
    norm_num at h''
    exact h''
  have hp' := L_pos N
  unfold aux
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) hp
    (by positivity) (by positivity)).trans ?_
  have cube : ((N:ℝ)^((1:ℝ)/3))^3 = N := by
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  exact le_of_eq (by ring_nf; rw [cube, mul_comm])


/-- Branch terms before cancellation: one scale count L N multiplies
the first two cases; in the third only the reduced work has that cost,
already included in aux. -/
def branch (N r p q : ℕ) (η : ℝ) : ℝ :=
  if N ≤ r^(3*q) then L N * main N r η
  else if N.log2*N.log2 < r then
    L N * ((N:ℝ)*r + main N r η / L N) + aux N r p q
  else (N:ℝ)*((r:ℝ)^(2+2*η)/Real.sqrt r) + aux N r p q

theorem main_mono {α β : ℝ} (N : ℕ) (hr : 0 < r) (h : α ≤ β) :
    main N r α ≤ main N r β := by
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
    (add_le_add_right h _)) (by positivity)

theorem width_le_main (N : ℕ) (hr : 0 < r) (hη : 0 ≤ η) :
    (N:ℝ) ≤ main N r η := by
  exact le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hr) (by linarith))

theorem wide_div (r : ℕ) (hr : 0 < r) (η : ℝ) :
    (r:ℝ)^(2+2*η)/Real.sqrt r = (r:ℝ)^(3/2+2*η) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by positivity)]
  ring_nf

theorem scalar_scans (hn : 0 < N) (hr : 0 < r) (hη : 0 ≤ η)
    (hm : N.log2*N.log2 < r) :
    L N * ((N:ℝ)*r) ≤ 4 * main N r (2*η) := by
  refine (mul_le_mul_of_nonneg_right (L_middle hn hm) (by positivity : (0:ℝ) ≤ N*r)).trans ?_
  have ht := main_mono N hr (show (0:ℝ) ≤ 2*η by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4))
  unfold main
  have he : (r:ℝ)^((3:ℝ)/2 + 0) = r * Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, show (3:ℝ)/2 + 0 = 1 + 1/2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]
  rw [he]
  exact le_of_eq (by ring)

theorem middle_cancel (N r : ℕ) (η : ℝ) :
    L N * ((N:ℝ)*r + main N r η / L N) = L N * ((N:ℝ)*r) + main N r η := by
  rw [mul_add, mul_div_cancel₀ _ (L_pos N).ne']

theorem branch_bound {C : ℝ} (hc : 0 < C) (hn : 0 < N) (hr : 0 < r)
    (hη : 0 ≤ η) (hp : L N ^ p ≤ C * (N:ℝ)^((1:ℝ)/3)) :
    branch N r p q η ≤ (3*q+6+C) * L r * main N r (2*η) := by
  have hm := width_le_main N hr (show 0 ≤ 2*η by linarith)
  have hm' := main_mono N hr (show η ≤ 2*η by linarith)
  have hg := L_ge r
  have hu : 0 ≤ main N r (2*η) := (Nat.cast_nonneg N).trans hm
  have hx : 5+C ≤ (3*q+6+C)*L r := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hg)
    linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  unfold branch
  split
  next h =>
    have h1 := L_polynomial hr h
    push_cast at h1
    refine mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right ?_ (L_pos r).le)) hm'
      (by unfold main; positivity) (by have := L_pos r; positivity)
    linarith
  next h =>
    have ha := (aux_le hn (lt_of_not_ge h) hp).trans (mul_le_mul_of_nonneg_left hm hc.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx hu)
    split
    next hb =>
      rw [middle_cancel]
      linarith [scalar_scans hn hr hη hb]
    next =>
      rw [wide_div r hr]
      change main N r (2*η) + aux N r p q ≤ _
      linarith

/-- Any fixed multiple of the three-branch expression fits the target.
No relation between log N and log r is required. -/
theorem all_aspects (p q : ℕ) (hη : 0 ≤ η) (hε : 2*η < ε) (A : ℝ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ r N : ℕ, 0 < r → r ≤ N →
      A * L r^p * branch N r p q η ≤ C * (N:ℝ) * (r:ℝ)^(3/2+ε) := by
  obtain ⟨B,hb,hB⟩ := log_power (by norm_num : (0:ℝ) < 1/3) p
  obtain ⟨D,hd,hD⟩ := log_power (sub_pos.mpr hε) (p+1)
  refine ⟨A * (3*q+6+B)*D, by positivity, ?_⟩
  intro r N hr hw
  have hn := hr.trans_le hw
  have h1 := branch_bound (q := q) hb hn hr hη (hB N hn)
  have h2 := hD r hr
  have hl := L_pos r
  have he : (r:ℝ)^(3/2+ε) = (r:ℝ)^(ε-2*η) * (r:ℝ)^(3/2+2*η) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  calc
    _ ≤ A * L r^p * ((3*q+6+B)*L r*main N r (2*η)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (A * (3*q+6+B)*main N r (2*η))*L r^(p+1) := by rw [pow_succ]; ring
    _ ≤ (A * (3*q+6+B)*main N r (2*η))*(D * (r:ℝ)^(ε-2*η)) :=
      mul_le_mul_of_nonneg_left h2 (by unfold main; positivity)
    _ = _ := by rw [he]; unfold main; ring

end Aspect
end
end WMI.Cost


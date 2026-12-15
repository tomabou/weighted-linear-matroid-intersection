import WMI.CostWide

/-!
# Uniform bound on witnessed event ledgers

This is **not** a proof of Contract.EpsilonUniform.  This module does not
construct a trace, verify a fast controller, or assert that its instruction
count fits these event rates. It verifies the branch conditions, optimization
postcondition and normalized charges *together* for any completed priced
trace, including the actual instruction count of the cold weight pass.
-/

namespace WMI.Cost.Summary
open WMI.Contract WMI.TensorPrune WMI.Cost.Trace WMI.Cost.Aspect
noncomputable section

variable {F : Type} [Field F] {r n d q : ℕ} {a : Problem F r n}

abbrev Full (ha : a.admissible d) := Trace.Chain a d (lengthBits r n d) (start ha)

def profile (a : Problem F r n) (xs : List (Fin n)) :=
  select (productColumn a.left a.right) xs ∅

abbrev Reduced (ha : a.admissible d) (xs : List (Fin n)) :=
  Wide.Chain a (profile a xs) d (lengthBits r n d) (Wide.seed _ ha)

/-- q is an upper bound on the degree of extra rank polynomial charges
in excess of the fourth degree used by the reduced run. -/
inductive Record (ha : a.admissible d) (q : ℕ) : Type where
  | scalar (short : n ≤ r^(3*(q+4))) (run : Full ha)
  | packed (long : r^(3*(q+4)) < n) (middle : n.log2*n.log2 < r) (run : Full ha)
  | wide (long : r^(3*(q+4)) < n) (large : r ≤ n.log2*n.log2)
      (xs : List (Fin n)) (sorted : xs.Pairwise fun i j => a.weight j ≤ a.weight i)
      (all : ∀ j, j ∈ xs) (run : Reduced ha xs)

namespace Record
variable {ha : a.admissible d}

def output : Record ha q → Option (Fin r → Fin n)
  | .scalar _ run => run.answer
  | .packed _ _ run => run.answer
  | .wide _ _ _ _ _ run => run.answer

theorem correct (T : Record ha q) : a.correct T.output := by
  cases T with
  | scalar _ c => exact c.correct ha
  | packed _ _ c => exact c.correct ha
  | wide _ _ _ hsort hall c =>
    exact c.correct ha (select_profile _ _ _ _ hsort hall)

/-- The packed and wide setup charge uses one polynomial envelope for
fixed tables and incomplete packets, summed across the digit schedule. -/
def base (p : ℕ) (η : ℝ) : Record ha q → ℝ
  | .scalar _ c => c.bill η 1
  | .packed _ _ c => c.bill η (L n) + aux n r (p+1) (q+4)
  | .wide _ _ _ _ _ c => c.bill η +
    ((n:ℝ)*((r:ℝ)^(2+2*η)/Real.sqrt r) + aux n r (p+1) (q+4))

/-- A separate fixed power p of the rank logarithm can pay for the
control, recursion and marker overhead in each ordinary event. -/
def charge (p : ℕ) (η : ℝ) (T : Record ha q) :=
  ((d+23+15*n+8*r:ℕ):ℝ) + L r^p*T.base p η

theorem reduced_extra (p : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    L n * (r:ℝ)^4 ≤ aux n r (p+1) (q+4) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hr.trans_le hn
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hL := L_ge n
  have hp : L n ≤ L n^(p+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by omega : 1 ≤ p+1)
  have hq := pow_le_pow_right₀ hr' (by omega : 4 ≤ q+4)
  have hx := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/3)
  rw [mul_comm]
  unfold aux
  have hv : (r:ℝ)^4 ≤ (n:ℝ)^((1:ℝ)/3)*(r:ℝ)^(q+4) :=
    hq.trans (le_mul_of_one_le_left (by positivity) hx)
  exact mul_le_mul hv hp (by linarith) (by positivity)

theorem branch_ge (p q : ℕ) (hr : 0 < r) {η : ℝ} (hη : 0 ≤ η) :
    (n:ℝ) ≤ branch n r p q η := by
  have hl := L_ge n
  have hp := L_pos n
  have hs := width_le_main n hr hη
  have haux : 0 ≤ aux n r p q := by unfold aux; positivity
  unfold branch
  split
  · exact hs.trans (le_mul_of_one_le_left (by unfold main; positivity) hl)
  split
  · rw [middle_cancel]
    linarith [show (0:ℝ) ≤ L n * (n*r) by positivity]
  · rw [wide_div r hr]
    exact (width_le_main n hr (show 0 ≤ 2*η by linarith)).trans (le_add_of_nonneg_right haux)

theorem base_le (p : ℕ) (T : Record ha q) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/2) :
    T.base p η ≤ (1144*((d:ℝ)+3)*L r + 1)*branch n r (p+1) (q+4) η := by
  have hr := ha.1
  have hnr := ha.2.1
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hl := L_pos r
  have hn := L_pos n
  have hm : (n:ℝ)*r ≤ main n r η := by
    unfold main
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpow := Real.rpow_le_rpow_of_exponent_le hr' (by linarith : (1:ℝ) ≤ 3/2+η)
    rwa [Real.rpow_one] at hpow
  have hg : 0 ≤ aux n r (p+1) (q+4) := by unfold aux; positivity
  have hmain : 0 ≤ main n r η := by unfold main; positivity
  cases T with
  | scalar short c =>
    rw [base, branch, ite_eq_left short]
    have h := c.full_bill ha η (by norm_num : (0:ℝ) < 1)
    rw [div_one] at h
    have ht := mul_le_mul_of_nonneg_left hm
      (by positivity : (0:ℝ) ≤ ((d:ℝ)+3)*L r*L n)
    linarith [mul_nonneg hn.le hmain]
  | packed long middle c =>
    rw [base, branch, ite_eq_right (not_le_of_gt long), ite_eq_left middle]
    have h := c.full_bill ha η hn
    have hu : (0:ℝ) ≤ L n * ((n:ℝ)*r+main n r η/L n) := by positivity
    rw [add_mul _ 1, one_mul]
    have hc : 572*((d:ℝ)+3)*L r ≤ 1144*((d:ℝ)+3)*L r := by
      linarith [show (0:ℝ) ≤ ((d:ℝ)+3)*L r by positivity]
    exact add_le_add (h.trans (mul_le_mul hc (le_add_of_nonneg_right hg) hu (by positivity)))
      (le_add_of_nonneg_left hu)
  | wide long large xs _ _ c =>
    rw [base, branch, ite_eq_right (not_le_of_gt long), ite_eq_right (not_lt_of_ge large)]
    have h := c.reduced_bill ha (select_card _ _) hη'
    have hx : (0:ℝ) ≤ (n:ℝ)*((r:ℝ)^(2+2*η)/Real.sqrt r) := by positivity
    have hp := mul_le_mul_of_nonneg_left
      ((reduced_extra (q := q) p hr hnr).trans (le_add_of_nonneg_left hx))
      (by positivity : (0:ℝ) ≤ 1144*((d:ℝ)+3)*L r)
    rw [add_mul _ 1, one_mul]
    rw [mul_assoc _ (L n) ((r:ℝ)^4)] at h
    exact add_le_add (h.trans hp) le_rfl

theorem charge_le (p : ℕ) (T : Record ha q) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/2) :
    T.charge p η ≤ 1200*((d:ℝ)+3)*L r^(p+1)*branch n r (p+1) (q+4) η := by
  let B := branch n r (p+1) (q+4) η
  have hr := ha.1
  have hnr := ha.2.1
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hr.trans_le hnr
  have hB : (n:ℝ) ≤ B := branch_ge _ _ hr hη
  have hLp : 1 ≤ L r ^ p := one_le_pow₀ (L_ge r)
  have hL := L_ge r
  have hB0 : 0 ≤ B := by linarith
  have h1 : 1 ≤ L r ^ p * L r := one_le_mul_of_one_le_of_one_le hLp hL
  have h2 : (n:ℝ) ≤ L r^p * L r * B :=
    hB.trans (le_mul_of_one_le_left hB0 h1)
  have h3 : L r^p * B ≤ L r^p * L r * B :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hL) hB0
  have h4 : ((d+23+15*n+8*r:ℕ):ℝ) ≤ ((d:ℝ)+46)*n := by
    push_cast
    linarith [show (r:ℝ) ≤ n by exact_mod_cast hnr,
      mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) d)]
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h6 : T.base p η ≤ (1144*((d:ℝ)+3)*L r+1)*B := T.base_le _ hη hη'
  have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ L r^p)
  have h8 := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (show 0 ≤ L r^p*L r*B by linarith)
  unfold charge
  rw [pow_succ]
  change _ ≤ 1200*((d:ℝ)+3)*(L r^p*L r)*B
  linarith

end Record

/-- Uniform in the dimensions, input, and completed trace. The order of
quantifiers places even the integer time constant before the input. -/
theorem normalized {ε η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1/2) (hε : 2*η < ε)
    (d p q : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ r n : ℕ, ∀ a : Problem F r n, ∀ ha : a.admissible d,
      ∀ T : Record ha q, a.correct T.output ∧
        T.charge p η ≤ (C:ℝ) * n * (r:ℝ)^(3/2+ε) := by
  obtain ⟨A,hA,h⟩ := all_aspects (p+1) (q+4) hη hε (1200*((d:ℝ)+3)) (by positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt A
  refine ⟨C, by exact_mod_cast hA.trans hC, ?_⟩
  intro r n a ha T
  refine ⟨T.correct, ((T.charge_le p hη hη').trans (h r n ha.1 ha.2.1)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.le (by positivity))
    (by positivity)

end
end WMI.Cost.Summary


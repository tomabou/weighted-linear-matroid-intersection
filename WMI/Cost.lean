import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite amortisation for a *single* bit scale of weighted linear matroid intersection.
The hypotheses of `Scale` are local execution facts to be discharged at the
GX/search refinement boundary. No asymptotic estimate is a field of `Scale`.
Indices of Augment Steps and of successful completions start at zero.
-/
namespace WMI.Cost
open Finset
noncomputable section

/-- Real-valued harmonic charge used only in analysis. -/
def H (n : ℕ) : ℝ := ∑ j ∈ range n, (1 : ℝ) / (j + 1 : ℝ)

theorem H_mono {a b : ℕ} (h : a ≤ b) : H a ≤ H b :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

theorem H_le_log {n : ℕ} (hn : 0 < n) : H n ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n; simp [H]
    have hn' : 0 < n := Nat.pos_of_ne_zero he
    have hp : (0 : ℝ) < n := by exact_mod_cast hn'
    have hp' : (0 : ℝ) < n + 1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp hp')
    rw [Real.log_div hp.ne' hp'.ne'] at h
    have hid : (n : ℝ) / (n + 1) - 1 = - (1 / (n + 1 : ℝ)) := by
      field_simp; ring
    rw [hid] at h
    unfold H at *
    rw [sum_range_succ, Nat.cast_succ]
    linarith [ih hn']

/-- A terminal cap of the clipped doubling scheduler: either the first
trial, or one retry after overflow on at least one side.
The second inequality is exactly what follows from
`q₁ > ⌈ng/r⌉`, without any real rounding operations. -/
def LastCap (r n q₀ q₁ h : ℕ) : Prop :=
  h = 1 ∨ ∃ g : ℕ, h = min (2*g) r ∧ (g < q₀ ∨ n*g < r*q₁)

theorem lastCap_mul {r n q₀ q₁ h : ℕ} (hc : LastCap r n q₀ q₁ h) :
    n * h ≤ n + 2*n*q₀ + 2*r*q₁ := by
  rcases hc with he | ⟨g, he, ha | hb⟩
  · rw [he, Nat.mul_one]; omega
  · rw [he]
    have hle := Nat.mul_le_mul_left n (min_le_left (2*g) r)
    have ha' := Nat.mul_le_mul_left n ha.le
    nlinarith
  · rw [he]
    have hle := Nat.mul_le_mul_left n (min_le_left (2*g) r)
    nlinarith

/-- A per-Step inventory of *accepted* epochs. q₀ and q₁ count first
entries in actually replayed prefixes, not speculative child calls. -/
structure Epochs (r n k : ℕ) where
  count : ℕ
  cap : ℕ → ℕ
  q₀ : ℕ → ℕ
  q₁ : ℕ → ℕ
  exhaustion : count ≤ k + 1
  firstLeft : ∑ e ∈ range count, q₀ e ≤ r
  firstRight : ∑ e ∈ range count, q₁ e ≤ n
  last : ∀ e < count, LastCap r n (q₀ e) (q₁ e) (cap e)

variable {r n k : ℕ}

theorem Epochs.cap_sum (E : Epochs r n k) (hr : 0 < r) (hn : 0 < n)
    (hk : k ≤ r) : ∑ e ∈ range E.count, E.cap e ≤ 6*r := by
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  refine (sum_le_sum fun e he => lastCap_mul (E.last e (mem_range.mp he))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, smul_eq_mul]
  have ha := Nat.mul_le_mul_left (2*n) E.firstLeft
  have hb := Nat.mul_le_mul_left (2*r) E.firstRight
  have hc := Nat.mul_le_mul_right n (show E.count ≤ 2*r by have := E.exhaustion; omega)
  nlinarith

/-- A convenient one-line alternative to Cauchy–Schwarz on Step totals.
At Step `j` charge a source budget divided by `j+1` and one `j+1`
for each epoch. -/
theorem sqrt_split {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    Real.sqrt x ≤ t + x / t := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith [sq_nonneg (Real.sqrt x - t), Real.sq_sqrt hx]

def Epochs.mass (E : Epochs r n k) : ℝ :=
  ∑ e ∈ range E.count, Real.sqrt (E.cap e)

theorem Epochs.mass_le (E : Epochs r n k) (hr : 0 < r) (hn : 0 < n)
    (hk : k ≤ r) (j : ℕ) :
    E.mass ≤ (j + 1 : ℝ) * (k + 1 : ℝ) + 6*r*(1/(j+1 : ℝ)) := by
  have ht : (0 : ℝ) < j+1 := by positivity
  unfold Epochs.mass
  refine (sum_le_sum fun e _ => sqrt_split (Nat.cast_nonneg (E.cap e)) ht).trans ?_
  rw [sum_add_distrib]
  simp only [div_eq_mul_inv, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
  have he : (E.count : ℝ) ≤ k+1 := by exact_mod_cast E.exhaustion
  have hc : ∑ e ∈ range E.count, (E.cap e : ℝ) ≤ 6*r := by
    exact_mod_cast E.cap_sum hr hn hk
  rw [mul_comm (E.count : ℝ), one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he ht.le)
    (mul_le_mul_of_nonneg_right hc (by positivity))


/-- Step boundaries. `advance` records the positive integer distances;
`gap` is the GX product invariant. -/
structure Scale (r n : ℕ) where
  rankPos : 0 < r
  width : r ≤ n
  steps : ℕ
  deficit : ℕ → ℕ
  delta : ℕ → ℕ
  successes : ℕ → ℕ
  epochs : ∀ j, Epochs r n (successes j)
  start : deficit 0 = r
  finish : deficit steps = 0
  decrease : ∀ j < steps, deficit j = successes j + deficit (j+1)
  progress : ∀ j < steps, 0 < j → 0 < successes j
  advance : ∀ j, j+1 < steps → delta j < delta (j+1)
  gap : ∀ j < steps, deficit j * delta j ≤ 5*r

namespace Scale
variable (S : Scale r n)

theorem total_successes : ∑ j ∈ range S.steps, S.successes j = r := by
  have aux (t : ℕ) (ht : t ≤ S.steps) :
      (∑ j ∈ range t, S.successes j) + S.deficit t = r := by
    induction t with
    | zero => simpa using S.start
    | succ t ih =>
      rw [sum_range_succ, add_assoc, ← S.decrease t ht]
      exact ih (by omega)
  simpa [S.finish] using aux S.steps le_rfl

theorem deficit_le {j : ℕ} (hj : j ≤ S.steps) : S.deficit j ≤ r := by
  induction j with
  | zero => exact S.start.le
  | succ j ih =>
    have h := S.decrease j hj
    have h' := ih (by omega)
    omega

theorem delta_ge {j : ℕ} (hj : j < S.steps) : j ≤ S.delta j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (S.advance j hj))

theorem steps_suffix {j : ℕ} (hj : j ≤ S.steps) (hj' : 0 < j) :
    S.steps ≤ j + S.deficit j := by
  induction hj using Nat.decreasingInduction with
  | self => omega
  | of_succ j hj ih =>
    have ha := S.decrease j hj
    have hb := S.progress j hj hj'
    have hc := ih (by omega)
    omega

theorem steps_linear : S.steps ≤ r+1 := by
  by_cases hs : 1 ≤ S.steps
  · have ha := S.steps_suffix hs (by decide)
    have hb := S.deficit_le hs
    omega
  · omega

/-- Square-root step count: evaluate the product invariant at the
middle Step and use progress in the remaining suffix. -/
theorem steps_sq : S.steps^2 ≤ 20*r + 1 := by
  let j := S.steps / 2
  by_cases h : 2 ≤ S.steps
  · have hj : 0 < j := by dsimp [j]; omega
    have hj' : j < S.steps := by dsimp [j]; omega
    have hf := S.steps_suffix hj'.le hj
    have hg := (Nat.mul_le_mul_left (S.deficit j) (S.delta_ge hj')).trans (S.gap j hj')
    have hm := Nat.mul_le_mul_right j hf
    have hw : S.steps ≤ 2*j+1 := by dsimp [j]; omega
    have hl : 2*j ≤ S.steps := by dsimp [j]; omega
    nlinarith [Nat.mul_le_mul_left S.steps hw, Nat.mul_le_mul_left (2*j) hl,
      Nat.mul_le_mul_left (S.steps - 2*j) hw, Nat.mul_sub_left_distrib S.steps S.steps (2*j)]
  · have h' : S.steps ≤ 1 := by omega
    nlinarith

theorem steps_sqrt : (S.steps : ℝ) ≤ 5 * Real.sqrt r := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast S.rankPos
  have hs : (S.steps : ℝ)^2 ≤ 20*r+1 := by exact_mod_cast S.steps_sq
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg r), Real.sqrt_nonneg (r : ℝ),
    show (0 : ℝ) ≤ S.steps by positivity]

theorem deficit_weighted : (∑ j ∈ range S.steps, (j+1)*S.successes j) =
    ∑ j ∈ range S.steps, S.deficit j := by
  have h (t : ℕ) (ht : t ≤ S.steps) :
      (∑ j ∈ range t, (j+1)*S.successes j) + t * S.deficit t =
      ∑ j ∈ range t, S.deficit j := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, sum_range_succ, add_assoc, ← Nat.mul_add,
        ← S.decrease t ht, Nat.succ_mul, ← add_assoc, ih (by omega)]
  simpa [S.finish] using h S.steps le_rfl

theorem deficit_sum : (∑ j ∈ range S.steps, (S.deficit j : ℝ)) ≤ 6*r*H S.steps := by
  unfold H
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have ht := mem_range.mp hj
  have hd := S.deficit_le ht.le
  have hg := (Nat.mul_le_mul_left (S.deficit j) (S.delta_ge ht)).trans (S.gap j ht)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℝ) < j+1)]
  exact_mod_cast (show S.deficit j * (j+1) ≤ 6*r by rw [Nat.mul_succ]; omega)

theorem exhaustion_charge : ∑ j ∈ range S.steps, (j+1) ≤
    (∑ j ∈ range S.steps, (j+1)*S.successes j) + 1 := by
  cases he : S.steps with
  | zero => simp
  | succ t =>
    rw [sum_range_succ', sum_range_succ']
    have hu : ∑ j ∈ range t, (j+1+1) ≤ ∑ j ∈ range t, (j+1+1)*S.successes (j+1) := by
      refine sum_le_sum fun j hj => Nat.le_mul_of_pos_right _ ?_
      exact S.progress _ (by rw [he]; exact Nat.succ_lt_succ (mem_range.mp hj)) (by omega)
    omega

def mass : ℝ := ∑ j ∈ range S.steps, (S.epochs j).mass

theorem mass_le_H : S.mass ≤ 18*r*H S.steps + 1 := by
  have hn := lt_of_lt_of_le S.rankPos S.width
  have localBound (j : ℕ) (hj : j ∈ range S.steps) :
      (S.epochs j).mass ≤
      (j+1 : ℝ)*(S.successes j + 1 : ℝ) + 6*r*(1/(j+1 : ℝ)) := by
    have ht := mem_range.mp hj
    have hd := S.deficit_le ht.le
    have hd' := S.decrease _ ht
    exact (S.epochs j).mass_le S.rankPos hn (by omega) _
  unfold mass
  refine (sum_le_sum localBound).trans ?_
  rw [sum_add_distrib, ← mul_sum, show (∑ j ∈ range S.steps, (1 : ℝ)/(j+1)) = H S.steps by rfl]
  simp only [mul_add, mul_one, sum_add_distrib]
  have he : (∑ j ∈ range S.steps, (j+1 : ℝ)) ≤
      (∑ j ∈ range S.steps, ((j+1 : ℝ)*S.successes j)) + 1 := by exact_mod_cast S.exhaustion_charge
  have hw : (∑ j ∈ range S.steps, (j+1 : ℝ)*S.successes j) =
      (∑ j ∈ range S.steps, (S.deficit j : ℝ)) := by exact_mod_cast S.deficit_weighted
  simp only [sum_add_distrib] at he
  linarith [S.deficit_sum]

theorem mass_le : S.mass ≤ 19*r*(1+Real.log (r+1)) := by
  have ha := (H_mono S.steps_linear).trans (H_le_log (Nat.succ_pos r))
  rw [Nat.cast_succ] at ha
  have hp : (1:ℝ) ≤ r := by exact_mod_cast S.rankPos
  have hx : 0 ≤ Real.log (r+1 : ℝ) := Real.log_nonneg (by linarith)
  nlinarith [S.mass_le_H, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
    mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hx]

end Scale

/-- One local equation per successful path, in chronological order.
`before i` sums the original (post-Double) prices of the two singletons
removed by path i.  Only the left one has lost the current adjustment.
`final` is the terminal dominance and initial feasibility comparison. -/
structure Paths (r : ℕ) where
  matched : ℕ → ℤ
  before : ℕ → ℤ
  adjust : ℕ → ℕ
  entering : ℕ → ℕ
  initial : matched 0 = 0
  gain : ∀ i < r, matched (i+1) - matched i - entering i = before i - adjust i
  final : matched r ≤ (∑ i ∈ range r, before i) + r
  gap : ∀ i < r, (r-i) * adjust i ≤ 5*r

namespace Paths
variable (P : Paths r)

theorem entering_sum : ∑ i ∈ range r, P.entering i ≤ r + ∑ i ∈ range r, P.adjust i := by
  have he := sum_congr (s₁ := range r) rfl (fun i hi => P.gain i (mem_range.mp hi))
  rw [sum_sub_distrib, sum_range_sub, P.initial, sum_sub_distrib] at he
  have hz : (∑ i ∈ range r, (P.entering i : ℤ)) ≤ (r:ℤ) + ∑ i ∈ range r, (P.adjust i : ℤ) := by
    linarith [P.final]
  exact_mod_cast hz

theorem adjust_sum : (∑ i ∈ range r, (P.adjust i : ℝ)) ≤ 5*r*H r := by
  rw [← sum_range_reflect, H, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℝ) < j+1)]
  have hg := P.gap (r-1-j) (by omega)
  rw [show r-(r-1-j)=j+1 by omega, Nat.mul_comm] at hg
  exact_mod_cast hg

def pivots : ℕ := 2 * ∑ i ∈ range r, P.entering i

theorem pivots_le_H : (P.pivots : ℝ) ≤ 2*r + 10*r*H r := by
  have he : (∑ i ∈ range r, (P.entering i : ℝ)) ≤ (r:ℝ) + ∑ i ∈ range r, (P.adjust i : ℝ) := by
    exact_mod_cast P.entering_sum
  unfold pivots
  push_cast
  linarith [P.adjust_sum]

theorem pivots_le : (P.pivots : ℝ) ≤ 12*r*(1+Real.log (r+1)) := by
  have ha := (H_mono (Nat.le_succ r)).trans (H_le_log (Nat.succ_pos r))
  rw [Nat.cast_succ] at ha
  have hx : 0 ≤ Real.log (r+1 : ℝ) := Real.log_nonneg (by simp)
  nlinarith [P.pivots_le_H, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
    mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hx]

end Paths

/-- The cap of trial i in a scheduler that doubles up to rank r. -/
def trialCap (r i : ℕ) := min (2 ^ i) r

theorem trial_cover (r : ℕ) : trialCap r (r.log2+1) = r :=
  min_eq_right (Nat.lt_log2_self.le)

theorem trial_count {t : ℕ} (h : ∀ i < t, 2 ^ i < r) :
    t + 1 ≤ r.log2 + 2 := by
  by_contra h'
  have h'' := h (r.log2 + 1) (by omega)
  exact (Nat.lt_log2_self.trans h'').false

theorem geometric_mass (t : ℕ) :
    ∑ i ∈ range (t+1), Real.sqrt ((2 : ℝ)^i) ≤ 4*Real.sqrt ((2 : ℝ)^t) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ]
    have h : 4*Real.sqrt ((2 : ℝ)^t) ≤ 3*Real.sqrt ((2 : ℝ)^(t+1)) := by
      have he := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^t)
      have he' := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^(t+1))
      have hex := he'.trans (pow_succ (2:ℝ) t)
      nlinarith [hex, Real.sqrt_nonneg ((2 : ℝ)^t), Real.sqrt_nonneg ((2 : ℝ)^(t+1)),
        show (0 : ℝ) ≤ 2^t by positivity]
    linarith

theorem trials_mass {t : ℕ} (h : ∀ i < t, 2 ^ i < r) :
    ∑ i ∈ range (t+1), Real.sqrt (trialCap r i) ≤ 5 * Real.sqrt (trialCap r t) := by
  rw [sum_range_succ]
  suffices hgoal : (∑ i ∈ range t, Real.sqrt (trialCap r i)) ≤ 4 * Real.sqrt (trialCap r t) by
    linarith
  cases t with
  | zero => simp
  | succ t =>
    have hc : 2^t ≤ trialCap r (t+1) := le_min (Nat.pow_le_pow_right (by decide) (by omega))
      (h t (by omega)).le
    have hc' : (2:ℝ)^t ≤ trialCap r (t+1) := by exact_mod_cast hc
    refine le_trans ?_ ((geometric_mass t).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc') (by norm_num)))
    refine sum_le_sum fun i _ => Real.sqrt_le_sqrt ?_
    exact_mod_cast (show trialCap r i ≤ 2^i from min_le_left _ _)

end
end WMI.Cost


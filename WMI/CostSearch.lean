import WMI.Cost
import WMI.FrozenSearch

/-!
The actual capped scheduler and the rectangle inventory at a recursion
level. We use an elementary scaled inequality instead of introducing
separate small- and large-side subsets in the Cauchy estimate.
-/
namespace WMI.Cost
open WMI.Search Finset
noncomputable section

variable {r n h k : ℕ}

/-- A frozen graph and its entry state. -/
structure Entry where
  graph : DAG
  seeds : List Seed
  high : Seen
  low : Seen

def Entry.tape (e : Entry) := reference e.graph e.seeds e.high e.low

def Entry.attempt (e : Entry) (r n : ℕ) := doubling r n e.graph e.seeds e.high e.low

/-- This is computed by the actual retry code; the default zero is
unreachable when the two first-entry bounds hold. -/
def Entry.accepted (e : Entry) (r n : ℕ) := ((e.attempt r n).getD (0, [])).1

theorem Entry.result (e : Entry) (hr : 0 < r)
    (h₀ : quantity false e.tape ≤ r) (h₁ : quantity true e.tape ≤ n) :
    e.attempt r n = some (e.accepted r n, answer e.tape) ∧
    LastCap r n (quantity false e.tape) (quantity true e.tape) (e.accepted r n) ∧
    ∃ t, t + 1 ≤ r.log2+2 ∧ e.accepted r n = trialCap r t ∧
      (∑ i ∈ range (t+1), Real.sqrt (trialCap r i)) ≤ 5 * Real.sqrt (e.accepted r n) := by
  obtain ⟨h, hres, _, hc⟩ := certified_doubling hr e.graph e.seeds e.high e.low h₀ h₁
  obtain ⟨t, _, he, hprev, _⟩ := doubling_index hr e.graph e.seeds e.high e.low h₀ h₁ hres
  have hh : e.accepted r n = h := by rw [accepted, attempt, hres]; rfl
  rw [hh]
  refine ⟨hres, hc, t, trial_count hprev, he, ?_⟩
  rw [he]
  exact trials_mass hprev

/-- The 'first entry once' and 'at most one exhaustion' bounds are
the only facts here required from the multi-epoch GX execution.
LastCap is derived, not a field of this inventory. -/
structure Replay (r n k : ℕ) where
  count : ℕ
  entry : ℕ → Entry
  exhaustion : count ≤ k+1
  left : ∑ i ∈ range count, quantity false (entry i).tape ≤ r
  right : ∑ i ∈ range count, quantity true (entry i).tape ≤ n

def Replay.epochs (R : Replay r n k) (hr : 0 < r) : Epochs r n k where
  count := R.count
  cap := fun i => (R.entry i).accepted r n
  q₀ := fun i => quantity false (R.entry i).tape
  q₁ := fun i => quantity true (R.entry i).tape
  exhaustion := R.exhaustion
  firstLeft := R.left
  firstRight := R.right
  last := by
    intro e he
    have hem := mem_range.mpr he
    have bound (b : Bool) :
        quantity b (R.entry e).tape ≤ ∑ i ∈ range R.count, quantity b (R.entry i).tape :=
      single_le_sum (f := fun i => quantity b (R.entry i).tape) (fun i _ => Nat.zero_le _) hem
    exact ((R.entry e).result hr ((bound false).trans R.left) ((bound true).trans R.right)).2.1

/-- The scalar quantity charged for an individual rectangular product,
before the factors for the inner dimension and exponent slack. -/
def rectangle (a s : ℝ) := max a s * Real.sqrt (min a s)

theorem rectangle_bound {a s h B : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hh : 0 < h) (hB : 1 ≤ B) (hcap : a ≤ B*h) :
    rectangle a s ≤ (a+B*s)*Real.sqrt h := by
  have hsh := Real.sqrt_pos.mpr hh
  have hb : 0 ≤ B := by linarith
  unfold rectangle
  rcases le_total a s with he | he
  · rw [max_eq_right he, min_eq_left he]
    have hf : Real.sqrt a ≤ B * Real.sqrt h := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hh.le]
      exact hcap.trans (mul_le_mul_of_nonneg_right (by nlinarith : B ≤ B^2) hh.le)
    nlinarith [mul_le_mul_of_nonneg_left hf hs, mul_nonneg ha hsh.le]
  · rw [max_eq_left he, min_eq_right he]
    have hm : Real.sqrt s * Real.sqrt h ≤ h+s := by
      nlinarith [Real.sq_sqrt hs, Real.sq_sqrt hh.le, sq_nonneg (Real.sqrt s - Real.sqrt h)]
    apply le_of_mul_le_mul_right _ hsh
    rw [mul_assoc, mul_assoc, Real.mul_self_sqrt hh.le]
    nlinarith [mul_le_mul_of_nonneg_left hm ha, mul_le_mul_of_nonneg_right hcap hs]

structure Level (r n h : ℕ) (side : Bool) where
  nodes : ℕ
  rows : ℕ → ℕ
  cols : ℕ → ℕ
  rowSum : ∑ i ∈ range nodes, rows i ≤ if side then n else r
  colSum : ∑ i ∈ range nodes, cols i ≤ if side then r else n
  cap : ∀ i < nodes, rows i ≤ normal r n h side

namespace Level
variable {side : Bool}
def mass (D : Level r n h side) : ℝ :=
  ∑ i ∈ range D.nodes, rectangle (D.rows i) (D.cols i)

theorem mass_bound (D : Level r n h side) {B : ℝ} (hh : 0 < h) (hB : 1 ≤ B)
    (hcap : (normal r n h side:ℝ) ≤ B*h) :
    D.mass ≤ (((if side then n else r) : ℕ) + B * ((if side then r else n) : ℕ)) *
      Real.sqrt h := by
  have hf (i : ℕ) (hi : i ∈ range D.nodes) :
      rectangle (D.rows i) (D.cols i) ≤ ((D.rows i:ℝ)+B*D.cols i)*Real.sqrt h :=
    rectangle_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hB
      ((Nat.cast_le.mpr (D.cap _ (mem_range.mp hi))).trans hcap)
  refine (sum_le_sum hf).trans ?_
  rw [← sum_mul, sum_add_distrib, ← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add
  · exact_mod_cast D.rowSum
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast D.colSum) (by linarith)

theorem left (D : Level r n h false) (hh : 0 < h) (hw : r ≤ n) :
    D.mass ≤ 2*n*Real.sqrt h := by
  have he : (normal r n h false:ℝ) ≤ 1*h := by rw [one_mul]; exact le_rfl
  refine (D.mass_bound hh le_rfl he).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [Bool.false_eq_true, ite_false, one_mul]
  linarith [show (r:ℝ) ≤ n by exact_mod_cast hw]

theorem right (D : Level r n h true) (hr : 0 < r) (hh : 0 < h) (hw : r ≤ n) :
    D.mass ≤ 3*n*Real.sqrt h := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hw' : (r:ℝ) ≤ n := by exact_mod_cast hw
  have he : (normal r n h true:ℝ) ≤ (2*n / (r:ℝ))*h := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr']
    have hf : normal r n h true * r ≤ 2*n*h := by
      change (n*h+r-1)/r*r ≤ _
      have hu := Nat.div_mul_le_self (n*h+r-1) r
      have hv := hw.trans (Nat.le_mul_of_pos_right n hh)
      rw [Nat.mul_assoc]
      omega
    exact_mod_cast hf
  have hB : 1 ≤ 2*n / (r:ℝ) := by rw [le_div_iff₀ hr']; linarith
  refine (D.mass_bound hh hB he).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [ite_true]
  rw [div_mul_cancel₀ _ hr'.ne']
  linarith

theorem both (D₀ : Level r n h false) (D₁ : Level r n h true)
    (hr : 0 < r) (hh : 0 < h) (hw : r ≤ n) {b : ℝ} (hb : 0 ≤ b)
    (hb' : b ≤ 2 * Real.sqrt r) :
    b*(D₀.mass + D₁.mass) ≤ 10*n*Real.sqrt (r*h : ℝ) := by
  have hs := add_le_add (D₀.left hh hw) (D₁.right hr hh hw)
  refine (mul_le_mul_of_nonneg_left hs hb).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_right hb' (by positivity : (0:ℝ) ≤
    2*n*Real.sqrt h + 3*n*Real.sqrt h)).trans ?_
  exact le_of_eq (by ring)

end Level
end
end WMI.Cost


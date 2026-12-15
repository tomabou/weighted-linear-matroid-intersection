import WMI.CostAspect
import WMI.CostSearch

/-!
Charging all epoch, step and pivot events of one GX scale.
Each multiplicity is proved from local inventories.  The last statement
bounds a normalized event ledger; the concrete counts for emitted instructions
per event, including the fixed matrix recipe and its overhead, are deliberately
not postulated here.
-/
namespace WMI.Cost
open Finset WMI.RAM Aspect
noncomputable section
variable {r n : ℕ}

def logCharge (r : ℕ) := 1 + Real.log (r+1)

theorem logCharge_ge (r : ℕ) : 1 ≤ logCharge r :=
  le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem logCharge_le (r : ℕ) : logCharge r ≤ 2 * L r := by
  have hp : (r:ℝ)+1 ≤ 2^(logUnit r) := by
    exact_mod_cast (show r+1 ≤ 2^(logUnit r) from
      (Nat.le_succ (r+1)).trans (Nat.lt_log2_self (n := r+2)).le)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (logUnit r))
  have hg := L_ge r
  unfold logCharge L at *
  linarith

def Scale.epochCount (S : Scale r n) := ∑ j ∈ range S.steps, (S.epochs j).count

theorem Scale.epoch_bound (S : Scale r n) : S.epochCount ≤ 3*r := by
  unfold epochCount
  refine (sum_le_sum (fun j _ => (S.epochs j).exhaustion)).trans ?_
  rw [sum_add_distrib, S.total_successes, sum_const, card_range, smul_eq_mul, Nat.mul_one]
  have := S.steps_linear
  have := S.rankPos
  omega

/-- A positive integer block capacity between √r and 2√r. -/
def blockSize (r : ℕ) := r.sqrt+1

theorem blockSize_bounds (hr : 0 < r) :
    Real.sqrt r ≤ (blockSize r:ℝ) ∧ (blockSize r:ℝ) ≤ 2*Real.sqrt r := by
  have hg : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  have hl : (r.sqrt:ℝ) ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by positivity) (by positivity), pow_two]
    exact_mod_cast Nat.sqrt_le r
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [pow_two]
    exact_mod_cast (Nat.lt_succ_sqrt r).le
  · unfold blockSize; rw [Nat.cast_add, Nat.cast_one]; linarith

/-- Split the pivot stream by side and Step. No flush is charged after
an individual path merely because it was successful. -/
structure Buffers (S : Scale r n) (P : Paths r) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  split : (∑ i ∈ range S.steps, (left i + right i)) = P.pivots

namespace Buffers
variable {S : Scale r n} {P : Paths r} (B : Buffers S P)

/-- A full-buffer flush per completed block and at most one partial one
per Step and side, even if the buffer at the boundary is empty. -/
def flushes : ℕ :=
  ∑ i ∈ range S.steps, (B.left i / blockSize r + B.right i / blockSize r + 2)

theorem flush_product :
    B.flushes * blockSize r ≤ P.pivots + S.steps * (2 * blockSize r) := by
  unfold flushes
  rw [sum_mul, ← B.split]
  have he : S.steps * (2 * blockSize r) = ∑ _i ∈ range S.steps, 2 * blockSize r := by simp
  rw [he, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [add_mul, add_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)) _

theorem flush_count : (B.flushes:ℝ) ≤ 22*Real.sqrt r*logCharge r := by
  have hr := S.rankPos
  have hb := (blockSize_bounds hr).1
  have hf : (B.flushes:ℝ)*blockSize r ≤ P.pivots + (S.steps:ℝ)*(2*blockSize r) := by
    exact_mod_cast B.flush_product
  have hp : (P.pivots:ℝ) ≤ 12*r*logCharge r := P.pivots_le
  have hg := logCharge_ge r
  have hh := Real.sq_sqrt (Nat.cast_nonneg r)
  have hroot := Real.sqrt_pos.mpr (show (0:ℝ) < r by exact_mod_cast hr)
  have hs := S.steps_sqrt
  have hlim : (B.flushes:ℝ) ≤ 12*Real.sqrt r*logCharge r + 2*S.steps := by
    apply le_of_mul_le_mul_right _ (hroot.trans_le hb)
    have hbase : (r:ℝ) ≤ Real.sqrt r * blockSize r := by
      exact (Real.mul_self_sqrt (Nat.cast_nonneg r)).symm.le.trans
        (mul_le_mul_of_nonneg_left hb hroot.le)
    linarith [mul_le_mul_of_nonneg_right hbase (by linarith : 0 ≤ logCharge r)]
  linarith [mul_le_mul_of_nonneg_left hg hroot.le]

/-- Layout, Hungarian, Double and flush count. -/
def fullEvents := 1 + 2*S.steps + B.flushes

theorem full_bound : (B.fullEvents:ℝ) ≤ 33*Real.sqrt r*logCharge r := by
  have hr : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast S.rankPos)
  have hg := logCharge_ge r
  unfold fullEvents
  push_cast
  linarith [B.flush_count, S.steps_sqrt, mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ Real.sqrt r)]

end Buffers

/-- Pivots and replay/control are charged by count; the factor 5
pays for all smaller discarded trials (trials_mass). -/
def workEvents (S : Scale r n) (P : Paths r) : ℝ := P.pivots + (S.epochCount:ℝ) + 5*S.mass

theorem work_bound (S : Scale r n) (P : Paths r) :
    workEvents S P ≤ 110*r*logCharge r := by
  have hp : (P.pivots:ℝ) ≤ 12*r*logCharge r := P.pivots_le
  have he : (S.epochCount:ℝ) ≤ 3*r := by exact_mod_cast S.epoch_bound
  have hm : S.mass ≤ 19*r*logCharge r := S.mass_le
  unfold workEvents
  linarith [mul_le_mul_of_nonneg_left (logCharge_ge r) (Nat.cast_nonneg (α := ℝ) r)]

/-- Normalized per-scale ledger. The multiplier g stands for r^η divided by
the number of lanes. Layout and static searches receive the same (larger)
unit charge as flushes; replay is included even for an empty epoch. -/
def ledger {S : Scale r n} {P : Paths r} (B : Buffers S P) (g : ℝ) :=
  B.fullEvents * ((n:ℝ) + n*r*g) + workEvents S P * ((n:ℝ) + n*Real.sqrt r*g)

theorem ledger_bound {S : Scale r n} {P : Paths r} (B : Buffers S P) {g : ℝ} (hg : 0 ≤ g) :
    ledger B g ≤ 143*logCharge r*(n*r+(n:ℝ)*r*Real.sqrt r*g) := by
  have hr : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast S.rankPos)
  have hs : Real.sqrt r ≤ r := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r)]
  have hl : 0 ≤ logCharge r := (by norm_num : (0:ℝ) ≤ 1).trans (logCharge_ge r)
  have hd := mul_le_mul_of_nonneg_right B.full_bound
    (by positivity : (0:ℝ) ≤ n + (n:ℝ)*r*g)
  have he := mul_le_mul_of_nonneg_right (work_bound S P)
    (by positivity : (0:ℝ) ≤ n + (n:ℝ)*Real.sqrt r*g)
  have hx := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ logCharge r * n)
  unfold ledger
  linarith

theorem ledger_lanes {S : Scale r n} {P : Paths r} (B : Buffers S P)
    (η : ℝ) {lanes : ℝ} (hl : 0 < lanes) :
    ledger B ((r:ℝ)^η/lanes) ≤ 286*L r*(n*r+main n r η/lanes) := by
  have hr := S.rankPos
  have he : main n r η / lanes = (n:ℝ)*r*Real.sqrt r*((r:ℝ)^η/lanes) := by
    unfold main
    rw [Real.sqrt_eq_rpow, show (3:ℝ)/2 + η = 1+1/2+η by ring,
      Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_one]
    ring
  rw [he]
  refine (ledger_bound B (by positivity : 0 ≤ (r:ℝ)^η/lanes)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [logCharge_le r]) (by positivity)


/-- A bit-scale trace. Field, pivot, and search code have separate
refinement obligations: this structure contains counts, not instructions. -/
structure DigitTrace (r n : ℕ) where
  steps : Scale r n
  paths : Paths r
  buffers : Buffers steps paths

def work (T : ℕ → DigitTrace r n) (K : ℕ) (η lanes : ℝ) :=
  ∑ i ∈ range K, ledger (T i).buffers ((r:ℝ)^η/lanes)

/-- Charge all K scales, including padding. The coefficient is fixed
before choosing either dimension. -/
theorem work_le {N d K : ℕ} (T : ℕ → DigitTrace r (N+r)) (η : ℝ)
    {lanes : ℝ} (hl : 0 < lanes) (hr : r ≤ N)
    (hk : K ≤ (d+3)*logUnit N) :
    work T K η lanes ≤
      572*((d:ℝ)+3)*L r* (L N*((N:ℝ)*r+main N r η / lanes)) := by
  have hrr : (r:ℝ) ≤ N := by exact_mod_cast hr
  have hK : (K:ℝ) ≤ (d+3 : ℝ)* L N := by unfold L; exact_mod_cast hk
  have hn : ((N+r:ℕ):ℝ) ≤ 2 * N := by rw [Nat.cast_add]; linarith
  have hm : main (N+r) r η ≤ 2 * main N r η := by
    unfold main
    rw [← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hg := L_pos r
  have hi : ((N+r:ℕ):ℝ)*r+main (N+r) r η/lanes ≤ 2*((N:ℝ)*r+main N r η/lanes) := by
    have h' := div_le_div_of_nonneg_right hm hl.le
    rw [mul_div_assoc] at h'
    linarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) r)]
  unfold work
  refine (sum_le_sum fun i _ => ledger_lanes (T i).buffers η hl).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  refine (mul_le_mul hK (mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 286*L r))
    (by unfold main; positivity) (by have := L_pos N; positivity)).trans ?_
  exact le_of_eq (by ring)

theorem packed_work {N d K : ℕ} (T : ℕ → DigitTrace r (N+r)) (η : ℝ)
    (hr : r ≤ N) (hk : K ≤ (d+3)*logUnit N) :
    work T K η (L N) ≤
      572*((d:ℝ)+3)*L r* (L N*((N:ℝ)*r)+main N r η) := by
  have he := work_le T η (L_pos N) hr hk
  rw [middle_cancel] at he
  exact he

theorem scalar_work {N d K : ℕ} (T : ℕ → DigitTrace r (N+r))
    {η : ℝ} (hη : 0 ≤ η) (hr : r ≤ N) (hk : K ≤ (d+3)*logUnit N) :
    work T K η 1 ≤
      1144*((d:ℝ)+3)*L r* (L N*main N r η) := by
  have he := work_le T η (by norm_num : (0:ℝ) < 1) hr hk
  rw [div_one] at he
  have hpos := (T 0).steps.rankPos
  have hm : (N:ℝ)*r ≤ main N r η := by
    unfold main
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpow := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hpos : (1:ℝ) ≤ r) (by linarith : (1:ℝ) ≤ 3/2+η)
    rwa [Real.rpow_one] at hpow
  have hL := L_pos r
  have hN := L_pos N
  refine he.trans ?_
  linarith [mul_le_mul_of_nonneg_left hm (by positivity :
    (0:ℝ) ≤ ((d:ℝ)+3)*L r*L N)]

end
end WMI.Cost


import WMI.Contract
import Mathlib.Data.Nat.Log

/-! Sorting O(r) signed/biased quotient keys across the actual word
width still costs O(n log(r+2)): do not mistake log n for log r when
the input is substantially wider than its rank. -/
namespace WMI.Search.Build

private theorem step_pow (k : ℕ) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ];omega

theorem rank_log_width {r n : ℕ} (hr : 0<r) (hn : r≤n) :
    r*((n+2).log2+1)≤n*((r+2).log2+4) := by
  let R := r+2
  let N := n+2
  let q := N/R
  have hp : 0<R := by unfold R;omega
  have hn0 : N≠0 := by unfold N;omega
  have p := Nat.mod_add_div N R
  have m := Nat.mod_lt N hp
  have small : N<R*(q+1) := by rw [Nat.mul_succ];dsimp [q];omega
  have bounded : N<2^(R.log2+1+q) := by
    calc
      N < R*(q+1) := small
      _ ≤ R*2^q := Nat.mul_le_mul_left _ (step_pow q)
      _ < 2^(R.log2+1)*2^q := Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
      _ = _ := (Nat.pow_add _ _ _).symm
  have lg := (Nat.log2_lt hn0).mpr bounded
  have quotient : r*q≤N :=
    (Nat.mul_le_mul_right q (show r≤R by unfold R;omega)).trans (by rw [Nat.mul_comm R q]; exact Nat.div_mul_le_self N R)
  have X : r*(N.log2+1)≤r*(R.log2+1+q) := Nat.mul_le_mul_left r (by omega)
  have Y := Nat.mul_le_mul_right (R.log2+1) hn
  have Z : N≤3*n := by unfold N;omega
  change r*(N.log2+1)≤n*(R.log2+4)
  rw [Nat.mul_add r (R.log2+1) q] at X
  rw [show R.log2+4=(R.log2+1)+3 by omega,Nat.mul_add n (R.log2+1) 3,Nat.mul_comm n 3]
  omega

theorem rank_word_width {r n b C : ℕ} (hr : 0<r) (hn : r≤n) (width : b≤WMI.Contract.wordBits C n) :
    r*b≤C*(n*((r+2).log2+4)) := by
  have M := Nat.mul_le_mul_left r width
  unfold WMI.Contract.wordBits at M
  rw [Nat.mul_left_comm r C] at M
  exact M.trans (Nat.mul_le_mul_left _ (rank_log_width hr hn))

end WMI.Search.Build

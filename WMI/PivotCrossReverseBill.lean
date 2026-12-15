import WMI.PivotCrossReverseBase
import WMI.CostLedger

/-! # Where reverse setup is charged
Transposition occurs after a genuine flush or Step rebase, not after a
tile and not on every pivot. The plan needs no broad transpose in the
very-wide branch: that branch restricts candidates first.
-/
namespace WMI.PivotCache.CrossBlock
open WMI.Packed WMI.StepTranspose WMI.Cost

theorem refresh_charge_le {q r n H c : ℕ} 
    (width : 2^H≤n) (rank : 2^H≤c*r) :
    refreshCharge q r n H * 2^H ≤ 105*q*(2+2*c)*n*r*(H+1) := by
  let L := (2:ℕ)^H
  have frac := Nat.div_mul_le_self (r*n) L
  have row := Nat.mul_le_mul_left r width
  have col := Nat.mul_le_mul_left n rank
  have wd := Nat.mul_le_mul width rank
  change r*L≤r*n at row
  change n*L≤n*(c*r) at col
  change L*L≤n*(c*r) at wd
  change q*(105*(r*n/L+r+n+L)*(H+1))*L ≤ _
  have calcBound : (r*n/L+r+n+L)*L ≤ (2+2*c)*n*r := by
    rw [show (r*n/L+r+n+L)*L = r*n/L*L+r*L+n*L+L*L by ring,
      show (2+2*c)*n*r=r*n+r*n+n*(c*r)+n*(c*r) by ring]
    omega
  have mulBound := Nat.mul_le_mul_left (105*q*(H+1)) calcBound
  exact (show q*(105*(r*n/L+r+n+L)*(H+1))*L =
    105*q*(H+1)*((r*n/L+r+n+L)*L) by ring).le.trans
    (mulBound.trans (le_of_eq (by ring)))

theorem refresh_scale {q r n H c : ℕ} {S : Scale r n} {P : Paths r}
    (B : Buffers S P) (width : 2^H≤n) (rank : 2^H≤c*r)  :
    (B.fullEvents:ℝ)*refreshCharge q r n H*(2^H:ℕ) ≤
      3465*q*(2+2*c)*n*r*Real.sqrt r*logCharge r*(H+1) := by
  have hr : ((refreshCharge q r n H:ℕ):ℝ)*(2^H:ℕ)≤
      105*q*(2+2*c)*n*r*(H+1) := by exact_mod_cast refresh_charge_le (q:=q) width rank
  have hB := B.full_bound
  calc
    _ = (B.fullEvents:ℝ)*((refreshCharge q r n H:ℕ)*(2^H:ℕ)) := by ring
    _ ≤ (33*Real.sqrt r*logCharge r)*(105*q*(2+2*c)*n*r*(H+1)) :=
      mul_le_mul hB hr (by positivity)
        (by have := logCharge_ge r; positivity)
    _ = _ := by ring

end WMI.PivotCache.CrossBlock

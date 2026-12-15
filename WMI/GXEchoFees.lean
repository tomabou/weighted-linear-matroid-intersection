import WMI.GXEchoOrder
import WMI.StepColumnFee

/-! # Explicit scalar compact Step charges
At H=0 the frozen permutation, transpose and mirror construction need
only quadratic time in compact size, independent of original word width. -/
namespace WMI.PivotCache.Rebase.Register.Generic.Echo
open WMI.StepTranspose WMI.Packed
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual WMI.PivotCache.TwinDual.Recode
variable {F : Type} [Field F] {q r n g h : ℕ} {e : F ≃ Fin q} {η : ℝ}
set_option maxHeartbeats 1800000

def orderConstant (P : Engines e η g h) :=
  (BasisInstall.Boot.setup P).length + ReverseMirror.Place.setupFee P+h+1000+800*q

def recodeConstant (P : Engines e η g h) :=
  2*SortedStep.slot P+3200 + 2*g+2*h+2*Place.exponent P+410+5*(114+224*q)*2+1050*q

private theorem size (r n : ℕ) :
    r*Seed.cols r n+r+Seed.cols r n+1≤5*(n+r+1)^2 := by
  have A : r≤n+r+1 := by omega
  have B : Seed.cols r n≤2*(n+r+1) := by unfold Seed.cols;omega
  have C := Nat.mul_le_mul A B
  have D := Nat.le_mul_of_pos_right (n+r+1) (Nat.succ_pos (n+r))
  nlinarith only [A,B,C,D,show 0<n+r+1 by omega]

private theorem transposes (q r n : ℕ) :
    CrossBlock.refreshCharge q r (Seed.cols r n) 0≤525*q*(n+r+1)^2 := by
  unfold CrossBlock.refreshCharge Planes.costPlane
  simp only [pow_zero,Nat.div_one,Nat.zero_add,Nat.mul_one]
  calc
    _ ≤ q*(105*(5*(n+r+1)^2)) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left 105 (size r n))
    _ = _ := by ring

theorem sort_le (P : Engines e η g h) (r n : ℕ) :
    sortFee P r n ≤ orderConstant P*(n+r+1)^2 := by
  let w := n+r+1
  let c := Seed.cols r n
  have A : r≤w := by unfold w;omega
  have B : c≤2*w := by unfold w c Seed.cols;omega
  have x : 1≤w := by unfold w;omega
  have x' : w≤w^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ x
  have m : Rows.parts c (2^0)≤c := Rows.parts_le (Nat.two_pow_pos _)
  have u := Nat.log2_le_self r
  have rc : r*Rows.parts c (2^0)≤2*w^2 :=
    (Nat.mul_le_mul A (m.trans B)).trans (by apply le_of_eq;ring)
  have a : r*r≤w^2 := by rw [pow_two];exact Nat.mul_le_mul A A
  have rate := Nat.mul_le_mul_right (11+7*q) rc
  let J := (BasisInstall.Boot.setup P).length+ReverseMirror.Place.setupFee P+h
  have fixed := Nat.le_mul_of_pos_right J (x.trans x')
  have stage : PriorityRows.ticks q 0 r c ≤ 1+10*w+2*w^2*(11+7*q) := by
    unfold PriorityRows.ticks
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  have bound : sortFee P r n≤J*w^2+500*w^2+2*w^2*(11+7*q)+525*q*w^2 := by
    have t := transposes q r n
    unfold sortFee BasisInstall.Boot.fixedFee ReverseMirror.Place.bootFee BasisInstall.Boot.fee
      BasisInstall.fee BasisOrder.fee BasisInstall.Boot.publishFee
    rw [Nat.add_mul  _ 15 r, Nat.mul_assoc 17]
    change CrossBlock.refreshCharge q r c 0≤525*q*w^2 at t
    unfold J at *
    unfold c at *
    omega
  refine bound.trans ?_
  change _≤(J+1000+800*q)*w^2
  nlinarith only [Nat.zero_le (w^2),Nat.zero_le (q*w^2)]

theorem arrange_le (P : Engines e η g h) (hr : 0<r) (hn : r≤n) :
    arrangeCost P r n ≤ recodeConstant P*(n+r+1)^2 := by
  let w := n+r+1
  have x : 1≤w := by unfold w;omega
  have x' : w≤w^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ x
  have xn : n≤w^2 := (by unfold w;omega : n≤w).trans x'
  have price := (SortedStep.linear hr hn (SortedStep.slot P)).trans
    (Nat.mul_le_mul_left _ xn)
  have cap := ColumnRecode.debit_le q 0 r (Seed.cols r n)
  simp only [pow_zero,Nat.div_one,Nat.zero_add,Nat.mul_one] at cap
  have debit := cap.trans (Nat.mul_le_mul_left _ (size r n))
  have rt := transposes q r n
  have base := Nat.le_mul_of_pos_right (2*g+2*h+2*Place.exponent P+410) (x.trans x')
  unfold w at *
  unfold recodeConstant arrangeCost Place.fixedFee Cold.fee
  linarith only [price,debit,rt,base]

end WMI.PivotCache.Rebase.Register.Generic.Echo

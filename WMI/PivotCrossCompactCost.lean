import WMI.PivotCrossCompactComplete
import WMI.PivotCrossCost

/-! The terminal mask and caller spill have strictly charged, linear
cost in the two selected row counts. They are absorbed in the same
block dimensions, not in a free alignment step. -/
namespace WMI.PivotCache.CrossBlock
open WMI.Packed

theorem compactTicks_eq (q rows k p : ℕ) :
    compactTicks q rows k p=prepTicks q rows k p+42+(13+6*q)*(rows+k) := by
  unfold compactTicks prepTicks Slice.maskedCost WMI.StepTranspose.TailRows.ticks
  ring

def compactOverhead (q rows k p : ℕ) :=
  compactTicks q rows k p+(2+PlaneRect.rectCost q rows p)+stripeCost q rows p

theorem compactOverhead_le {q rows k p u v : ℕ}
    (hu : 0<u) (huv : u≤v) (hr : rows≤u) (hk : k≤u) (hp : p≤v) :
    compactOverhead q rows k p+72 ≤ (308+63*q+12*q*q)*(u*v) := by
  have old := overhead_rect hu huv hr hk hp (q:=q)
  have eq : compactOverhead q rows k p+72 =
      crossOverhead q rows k p+114+(13+6*q)*(rows+k) := by
    unfold compactOverhead crossOverhead
    rw [compactTicks_eq]
    omega
  rw [eq]
  have hg : 0<u*v := Nat.mul_pos hu (hu.trans_le huv)
  have const := Nat.le_mul_of_pos_right 114 hg
  have hbase : u≤u*v := Nat.le_mul_of_pos_right _ (hu.trans_le huv)
  have hrows : rows+k≤2*(u*v) := by omega
  have linear := Nat.mul_le_mul_left (13+6*q) hrows
  rw [show (308+63*q+12*q*q)*(u*v) =
      (168+51*q+12*q*q)*(u*v)+114*(u*v)+(13+6*q)*(2*(u*v)) by ring]
  omega

end WMI.PivotCache.CrossBlock


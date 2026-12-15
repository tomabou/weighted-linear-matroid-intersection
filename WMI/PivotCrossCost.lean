import WMI.PivotCrossComplete

/-! # Contiguous slices do not pay a per-lane or full-width scan -/
namespace WMI.PivotCache.CrossBlock
open WMI.Packed

def crossOverhead (q rows k p : ℕ) :=
  prepTicks q rows k p + (2+PlaneRect.rectCost q rows p) + stripeCost q rows p

theorem crossOverhead_eq (q rows k p : ℕ) :
    crossOverhead q rows k p =
      65+31*rows+12*k+10*p+(11+7*q)*(rows*k)+(7+13*q)*(k*p)+
        (32+31*q+12*q*q)*(rows*p) := by
  unfold crossOverhead prepTicks Slice.gatherCost Slice.rowCost
    PlaneRect.rectCost PlaneRect.lineCost stripeCost IndexCopy.rectCost IndexCopy.lineCost
  ring

/-- Both the thin square and wide aspect use the exact same operand
materializer. The bound includes the final stripe-major zero-plane
layout, not just the bill for the multiplication engine. -/
theorem overhead_rect {q rows k p u v : ℕ} (hu : 0<u) (huv : u≤v)
    (hr : rows≤u) (hk : k≤u) (hp : p≤v) :
    crossOverhead q rows k p ≤ (168+51*q+12*q*q)*(u*v) := by
  let z := u*v
  have hv : 0<v := hu.trans_le huv
  have hu' : u≤z := Nat.le_mul_of_pos_right _ hv
  have hv' : v≤z := Nat.le_mul_of_pos_left _ hu
  have hz : 0<z := Nat.mul_pos hu hv
  have k0 : 65≤65*z := Nat.le_mul_of_pos_right _ hz
  have k1 := Nat.mul_le_mul_left 31 (hr.trans hu')
  have k2 := Nat.mul_le_mul_left 12 (hk.trans hu')
  have k3 := Nat.mul_le_mul_left 10 (hp.trans hv')
  have k4 := Nat.mul_le_mul_left (11+7*q) (Nat.mul_le_mul hr (hk.trans huv))
  have k5 := Nat.mul_le_mul_left (7+13*q) (Nat.mul_le_mul hk hp)
  have k6 := Nat.mul_le_mul_left (32+31*q+12*q*q) (Nat.mul_le_mul hr hp)
  change (11+7*q)*(rows*k)≤(11+7*q)*z at k4
  change (7+13*q)*(k*p)≤(7+13*q)*z at k5
  change (32+31*q+12*q*q)*(rows*p)≤(32+31*q+12*q*q)*z at k6
  rw [crossOverhead_eq]
  change _≤(168+51*q+12*q*q)*z
  rw [show (168+51*q+12*q*q)*z =
    65*z+31*z+12*z+10*z+(11+7*q)*z+(7+13*q)*z+(32+31*q+12*q*q)*z by ring]
  omega

end WMI.PivotCache.CrossBlock


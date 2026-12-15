import WMI.TwinDualPlace

/-! Scratch-safe envelopes for the fixed numerical suffix slabs. -/
namespace WMI.PivotCache.TwinDual.PlaceFixed
open WMI.RAM WMI.Packed WMI.PivotCache.Seed
variable {q r n H g h : ℕ}

theorem vTranspose_guard_fits (S : Twin.Space q r n g h) :
    (cols r n+1)*Rows.stride (r+1) q (2^H)≤slabWidth q n := by
  let A := n+2
  have hr := S.rank
  have hk : cols r n+1≤3*A := by unfold cols A;omega
  have hp : Rows.parts (r+1) (2^H)≤A :=
    (Rows.parts_le (Nat.two_pow_pos H)).trans (by unfold A;omega)
  have H := Nat.mul_le_mul hk (Nat.mul_le_mul_right q hp)
  rw [show 3*A*(A*q)=3*(q*(A*A)) by ring] at H
  apply le_trans H
  have hq : q+1≤2^q := Nat.lt_two_pow_self
  have hx : 3*q≤A^(q+5) := by
    calc
      _ ≤ 32*(q+1) := by omega
      _ ≤ 2^5*2^q := Nat.mul_le_mul_left 32 hq
      _ = 2^(q+5) := by rw [←pow_add,Nat.add_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by unfold A;omega) _
  have hb := Nat.mul_le_mul_right (A*A) hx
  rw [←pow_two,←pow_add] at hb
  unfold slabWidth
  change _≤A^(q+7)
  simpa only [pow_two,Nat.mul_assoc] using hb

end WMI.PivotCache.TwinDual.PlaceFixed

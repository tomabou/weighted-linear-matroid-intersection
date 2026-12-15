import WMI.StepColumnFixed

/-! Packed Step layout is charged at the physical packet granularity.
The algebraic field size q is fixed, but all q-dependence is explicit. -/
namespace WMI.StepTranspose.ColumnRecode
open WMI.Packed

theorem debit_le (q H r n : ℕ) :
    debit q H r n ≤ (114+224*q)*(r*n/(2^H)+r+n+2^H)*(H+1) := by
  let L := 2^H
  let T := r*n/L+r+n+L
  have A : r*Rows.parts n L≤T := by
    calc
      _ ≤ (Rows.parts r L*L)*Rows.parts n L :=
        Nat.mul_le_mul_right _ (Rect.cover r L (Nat.two_pow_pos H))
      _ = L*(Rows.parts r L*Rows.parts n L) := by ring
      _ ≤ _ := Transfer.packet_count r n L (Nat.two_pow_pos H)
  have B : n*Rows.parts r L≤T := by
    calc
      _ ≤ (Rows.parts n L*L)*Rows.parts r L :=
        Nat.mul_le_mul_right _ (Rect.cover n L (Nat.two_pow_pos H))
      _ = L*(Rows.parts n L*Rows.parts r L) := by ring
      _ ≤ n*r/L+n+r+L := Transfer.packet_count n r L (Nat.two_pow_pos H)
      _ = T := by unfold T;rw [Nat.mul_comm n r];omega
  have Lpos := Nat.two_pow_pos H
  have TP : 1≤T := (show 1≤L from Lpos).trans (Nat.le_add_left _ _)
  have hp : Rows.parts r L≤r := Rows.parts_le Lpos
  have costs : debit q H r n =
      61+36*n+6*Rows.parts r L+11*(n*Rows.parts r L)+7*q*(n*Rows.parts r L)+
        7*q*(r*Rows.parts n L)+210*q*(T*(H+1)) := by
    unfold debit ColumnRelative.installTicks ColumnRelative.ticks ColumnCommit.fee
      PriorityColumns.cost PriorityRows.ticks Planes.costPlane ColumnCommit.words Rows.stride
    unfold T L
    rw [Nat.mul_comm n r]
    have eq : r*n/(2^H)+n+r+2^H=r*n/(2^H)+r+n+2^H := by omega
    rw [eq]
    ring
  have a := Nat.mul_le_mul_left (7*q) A
  have b := Nat.mul_le_mul_left (7*q) B
  have one : 61≤61*T := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 61 TP
  have hh : T≤T*(H+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have vv := Nat.mul_le_mul_left (114+14*q) hh
  have eq1 : (114+14*q)*T=114*T+2*(7*q*T) := by ring
  rw [eq1] at vv
  have bound' : 61+36*n+6*Rows.parts r L+11*(n*Rows.parts r L)+7*q*(n*Rows.parts r L)+
        7*q*(r*Rows.parts n L) ≤ 114*T+2*(7*q*T) := by
    have ht : r+n≤T := by
      unfold T
      rw [Nat.add_assoc (r*n/L) r n]
      exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    omega
  rw [costs]
  change _≤(114+224*q)*T*(H+1)
  rw [show (114+224*q)*T*(H+1)=(114+14*q)*(T*(H+1))+210*q*(T*(H+1)) by ring]
  exact Nat.add_le_add_right (bound'.trans vv) _
 
end WMI.StepTranspose.ColumnRecode

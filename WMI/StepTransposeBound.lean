import WMI.StepTransposeTransfer

/-! Ceiling accounting for charging a grid of independently moved planes.
This does not supply the grid traversal or resize the Step's role tables. -/
namespace WMI.StepTranspose.Transfer
open WMI.Packed

theorem packet_count (z y L : ℕ) (hL : 0 < L) :
    L*(Rows.parts z L*Rows.parts y L) ≤ z*y/L+z+y+L := by
  have p (a : ℕ) : L*Rows.parts a L ≤ a+L := by
    unfold Rows.parts
    rw [Nat.mul_comm]
    have n := Nat.div_mul_le_self (a+L-1) L
    omega
  have h := Nat.mul_le_mul (p z) (p y)
  have h' : L*(L*(Rows.parts z L*Rows.parts y L)) ≤ z*y+L*(z+y+L) := by
    calc
      _ = (L*Rows.parts z L)*(L*Rows.parts y L) := by ring
      _ ≤ (z+L)*(y+L) := h
      _ = _ := by ring
  have mod := Nat.mod_lt (z*y) hL
  have div := Nat.div_add_mod (z*y) L
  by_contra nd
  have n : z*y/L+z+y+L+1 ≤ L*(Rows.parts z L*Rows.parts y L) := by omega
  have v := Nat.mul_le_mul_left L n
  have eq : L*(z*y/L+z+y+L+1) = L*(z*y/L)+L*(z+y+L)+L := by ring
  rw [eq] at v
  omega

theorem plane_cost (L H : ℕ) (hL : 0<L) :
    Bound L H ≤ 64*L*(H+1) := by
  unfold Bound tileBound
  have h₂₄ : 24 ≤ 24*L := by simpa using Nat.mul_le_mul_left 24 hL
  have h₁₁ : 11*H ≤ 11*(L*H) := by
    exact Nat.mul_le_mul_left 11 (by simpa using Nat.mul_le_mul_right H hL)
  have ht : 20+32*L+(4+(11+29*L)*H) = 24+32*L+11*H+29*(L*H) := by ring
  rw [ht,show 64*L*(H+1)=64*L+64*(L*H) by ring]
  omega

theorem grid_charge (q z y H : ℕ) :
    q*Rows.parts z (2^H)*Rows.parts y (2^H)*Bound (2^H) H ≤
      64*q*(z*y/(2^H)+z+y+2^H)*(H+1) := by
  let L:=2^H
  change q*Rows.parts z L*Rows.parts y L*Bound L H ≤
    64*q*(z*y/L+z+y+L)*(H+1)
  calc
    _ ≤ (q*Rows.parts z L*Rows.parts y L)*(64*L*(H+1)) :=
      Nat.mul_le_mul_left _ (plane_cost L H (Nat.two_pow_pos _))
    _ = (64*q*(L*(Rows.parts z L*Rows.parts y L)))*(H+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right (H+1)
      (Nat.mul_le_mul_left (64*q) (packet_count z y L (Nat.two_pow_pos _)))

end WMI.StepTranspose.Transfer

import WMI.SearchTallExec

/-!
# Tail-inclusive clocks and storage for source-lane assembly

The term a+k (not a·L or a·k) covers the incomplete packets. In
particular the same estimate applies to a single call, one live
factor and the empty factor table. There is one additive tile term L.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}

theorem packed_area (a k L : ℕ) (hL : 0<L) :
    a*Rows.parts k L≤a*k/L+a := by
  have cover : Rows.parts k L*L≤k+L := by
    unfold Rows.parts
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have bound := Nat.mul_le_mul_left a cover
  rw [← Nat.mul_assoc,Nat.mul_add] at bound
  have div := (Nat.le_div_iff_mul_le hL).mpr bound
  rw [Nat.mul_comm a L,Nat.add_mul_div_left _ _ hL] at div
  exact div

theorem extended_area (a k L : ℕ) (hL : 0<L) :
    (Rows.parts a L*L+1)*Rows.parts k L≤a*k/L+a+2*k+L := by
  have bound : Rows.parts a L*L≤a+L :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have sum := Nat.mul_le_mul_right (Rows.parts k L) (Nat.add_le_add_right bound 1)
  rw [Nat.add_mul (a+L),Nat.one_mul,Nat.add_mul a L,Nat.mul_comm L (Rows.parts k L)] at sum
  have ha := packed_area a k L hL
  have len : Rows.parts k L*L≤k+L := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have le := Rows.parts_le (n:=k) hL
  omega

def area (a k H : ℕ) := a*k/(2^H)+a+k+2^H

theorem scratch_bound (d q a k H : ℕ) :
    Planes.endDst d q H a k ≤ d+3*q*area a k H := by
  have nonneg := Nat.zero_le (a*k/(2^H))
  have pos := Nat.two_pow_pos H
  have e := extended_area k a _ pos
  rw [Nat.mul_comm k a] at e
  have u : (Rows.parts k (2^H)*2^H+1)*Rows.parts a (2^H)+1≤3*area a k H := by
    unfold area;omega
  have l := Nat.mul_le_mul_right q u
  change d+(Rows.parts k (2^H)*2^H+1)*(Rows.parts a (2^H)*q)+q≤_
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at l
  rw [show 3*area a k H*q=3*q*area a k H by ring] at l
  omega

theorem bill (q a k H : ℕ) :
    ticks q a k H ≤ (100+120*q)*area a k H*(H+1) := by
  let v := area a k H
  have nonneg := Nat.zero_le (a*k/(2^H))
  have pos := Nat.two_pow_pos H
  have ha : a≤v := by unfold v area;omega
  have hk : k≤v := by unfold v area;omega
  have hp : 1≤v := by unfold v area;omega
  have pack : a*Rows.parts k (2^H)≤v := by
    apply le_trans (packed_area a k _ pos);unfold v area;omega
  have h1 := Nat.mul_le_mul_left (11+7*q) pack
  have h2 := Nat.mul_le_mul_left (13+6*q) hk
  have h3 := Nat.mul_le_mul_left (100+15*q) (Nat.le_mul_of_pos_right v (Nat.succ_pos H))
  have work : 57+10*a+(11+7*q)*(a*Rows.parts k (2^H))+(13+6*q)*k≤(100+15*q)*v*(H+1) := by
    rw [← Nat.mul_assoc] at h3
    apply le_trans _ h3
    linarith only [h1,h2,hp,ha,Nat.zero_le (q*v)]
  change ticks q a k H ≤ (100+120*q)*v*(H+1)
  unfold ticks copyTicks IndexCopy.rectCost IndexCopy.lineCost
  rw [show Planes.costPlane a k H=105*v*(H+1) from rfl]
  linarith only [work]

end WMI.Search.Gather.Tall

import WMI.PivotTwinVPeriod

/-! The extra Vᵀ clock is linear in the ground size per chronological
pivot. With L≤sqrt(rank) it is absorbed by the packed all-phase budget,
without treating any materialization pass as free. -/
namespace WMI.PivotCache.TwinDual.VBank
open WMI.RAM WMI.Cost WMI.Packed WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side)
variable {F : Type} [Field F] {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h}

def upkeepConstant (P : Engines e η g h) := portFee P+g+h+64+12*q

theorem unit_linear (P : Engines e η g h) (pos : 0<n) (x : Bool) :
    stepFee P r n x≤upkeepConstant P*cols r n := by
  unfold stepFee upkeepConstant ReverseV.afterBill ReverseV.ticks
  rw [show (portFee P+g+h+64+12*q)*cols r n =
       (portFee P+g+h+54)*cols r n+(12*q+10)*cols r n by ring]
  have p : 0<cols r n := pos.trans_le (by unfold cols;omega)
  have B := Nat.le_mul_of_pos_right (portFee P+g+h+54) p
  have G : side g h x≤g+h := by cases x <;> simp [side]
  omega

theorem cumulative {H : ℕ} (P : Engines e η g h) (A : Paths r) (hn : 0<n) (hr : r≤n)
    (hl : ((2:ℕ)^H:ℝ)≤Real.sqrt r) :
    (A.pivots:ℝ)*upkeep P r n*((2:ℕ)^H:ℝ)≤
      72*(upkeepConstant P:ℝ)*n*r*Real.sqrt r*logCharge r := by
  have f := unit_linear (r:=r) (n:=n) P hn false
  have g := unit_linear (r:=r) (n:=n) P hn true
  have size : cols r n≤3*n := by unfold cols;omega
  have hN : 2*(upkeepConstant P*cols r n)≤6*upkeepConstant P*n := by
    rw [show 6*upkeepConstant P*n=2*(upkeepConstant P*(3*n)) by ring]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ size)
  have h : (upkeep P r n:ℝ)≤6*(upkeepConstant P:ℝ)*n := by
    have z : upkeep P r n≤6*upkeepConstant P*n := by
      unfold upkeep
      omega
    exact_mod_cast z
  have hp : (A.pivots:ℝ)≤12*r*logCharge r := A.pivots_le
  calc
    _ ≤ (12*r*logCharge r)*(6*(upkeepConstant P:ℝ)*n)*Real.sqrt r := by
      have L : 0≤logCharge r := (by norm_num : (0:ℝ)≤1).trans (logCharge_ge _)
      gcongr
    _ = _ := by ring

end WMI.PivotCache.TwinDual.VBank

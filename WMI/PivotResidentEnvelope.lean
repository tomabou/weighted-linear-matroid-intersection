import WMI.PivotResidentOuter
import WMI.PivotRegisterDyadic
import WMI.PivotTwinVCharge
import WMI.PivotCrossReverseBill

/-! # Explicit rates for the native queue

The numerical packing width is rounded to a power of two. The loss
of a factor two is paid *also* inside the full-flush multiplication
term, not only in the linear scan. All rates concern the physical
padded bank width (n+r)+r. -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable {orig : State b} {C : Calls} {K R : ℝ} 
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Resident
set_option maxHeartbeats 1600000
open WMI.Packed
variable {ρ σ E : ℝ}

theorem rounding (hr : 0<r) (n Q : ℕ) (η : ℝ) :
    (r:ℝ)^η/(2:ℝ)^(depth r n Q) ≤ 2*((r:ℝ)^η/Full.lanes n r Q) := by
  unfold depth Full.lanes
  split
  · simp only [pow_zero, div_one]
    linarith [show 0≤(r:ℝ)^η by positivity]
  · have ratio : L n ≤ 2*(2:ℝ)^(logUnit n).log2 := by
      have upper : logUnit n < 2^((logUnit n).log2+1) := Nat.lt_log2_self
      rw [pow_succ,Nat.mul_comm] at upper
      unfold L
      exact_mod_cast upper.le
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (L_pos n)]
    linarith only [mul_le_mul_of_nonneg_left ratio (by positivity : 0≤(r:ℝ)^η)]

theorem parts_charge (D : Dyadic r n H ρ) :
    ((r+Rows.parts (Seed.cols r n) (2^H):ℕ):ℝ) ≤ 10*n*ρ := by
  have a := Nat.div_mul_le_self (Seed.cols r n+2^H-1) (2^H)
  have b := D.short
  have c := D.lanes
  have d := D.width
  have num : (r+Rows.parts (Seed.cols r n) (2^H))*2^H ≤ 5*n := by
    rw [Nat.add_mul]
    unfold Rows.parts Seed.cols at *
    omega
  have f : ((r+Rows.parts (Seed.cols r n) (2^H):ℕ):ℝ)*2^H ≤ 5*n := by exact_mod_cast num
  have q := mul_le_mul_of_nonneg_left D.ratio (by positivity : 0≤5*(n:ℝ))
  rw [←mul_div_assoc,mul_one] at q
  exact ((le_div_iff₀ (by positivity)).mpr f).trans (by linarith only [q])

theorem refresh_charge (D : Dyadic r n H ρ) (q : ℕ) :
    (CrossBlock.refreshCharge q r (Seed.cols r n) H:ℝ) ≤ 2520*q*L r*heavy r n ρ := by
  have cap := D.lanes
  have rank := D.width
  have w : 2^H≤Seed.cols r n := by unfold Seed.cols;omega
  have ch := CrossBlock.refresh_charge_le (q:=q) w (by simpa using cap : 2^H ≤ 1*r)
  have sz := Nat.mul_le_mul (Nat.mul_le_mul_right r
    (Nat.mul_le_mul_left (105*q*(2+2*1)) (show Seed.cols r n≤3*n by unfold Seed.cols;omega))) D.level
  have e : (CrossBlock.refreshCharge q r (Seed.cols r n) H:ℝ)*(2:ℝ)^H ≤
      105*q*(2+2*1)*(3*n)*r*L r := by
    unfold L
    exact_mod_cast ch.trans sz
  have l := L_pos r
  have v := mul_le_mul_of_nonneg_left D.ratio
    (by positivity : 0≤(105:ℝ)*q*(2+2*1)*(3*n)*r*L r)
  rw [←mul_div_assoc,mul_one] at v
  have m := ((le_div_iff₀ (by positivity)).mpr e).trans v
  unfold heavy
  linarith only [m,show 0≤(q:ℝ)*L r*n by positivity]

def baseFee (q g : ℕ) := 20*(268+63*q+24*q*q)+(3*g+100)

theorem single (D : Dyadic r n H ρ) (q g : ℕ) :
    (ReverseEager.pivotUnit q g r (Seed.cols r n) H:ℝ) ≤ baseFee q g*light r n ρ := by
  have hr := D.pos
  have hn := D.width
  have nn := D.nonneg
  have p : 0<n := hr.trans_le hn
  have k : 2*(g+32)+8+(Bank.probeBill g r+1) ≤ (3*g+100)*n := by
    unfold Bank.probeBill
    rw [Bank.position_length]
    have a := Nat.le_mul_of_pos_right (3*g) p
    have m := Nat.sqrt_le_self r
    rw [Nat.add_mul]
    omega
  have cost := mul_le_mul_of_nonneg_left (mul_le_mul (parts_charge D)
    (blockSize_bounds hr).2 (by positivity) (by positivity))
    (by positivity : 0≤(268:ℝ)+63*q+24*q*q)
  have bound : 2*((g:ℝ)+32)+8+(Bank.probeBill g r+1) ≤ (3*g+100)*(n:ℝ) := by
    exact_mod_cast k
  have l : (r:ℝ)≤n := by exact_mod_cast hn
  have k := mul_nonneg (by positivity : 0≤3*(g:ℝ)+100) (by positivity : 0≤(n:ℝ)*Real.sqrt r*ρ)
  have u := mul_nonneg (by positivity : 0≤(268:ℝ)+63*q+24*q*q) (by positivity : 0≤(n:ℝ))
  unfold ReverseEager.pivotUnit baseFee light
  push_cast at cost ⊢
  linarith only [cost,bound,k,u]

def ordinary (P : Engines e η g h) := 69+baseFee q g+baseFee q h+6*VBank.upkeepConstant P

theorem pair (D : Dyadic r n H ρ) (P : Engines e η g h) :
    unitFee P r n H ≤ ordinary P*light r n ρ := by
  have h₀ := D.pos.trans_le D.width
  have h₁ := D.width
  have h₂ := D.nonneg
  have positions : Seed.cols r n≤3*n := by unfold Seed.cols;omega
  have total : VBank.upkeep P r n≤6*VBank.upkeepConstant P*n := by
    unfold VBank.upkeep
    have a := (VBank.unit_linear (r:=r) P h₀ false).trans (Nat.mul_le_mul_left _ positions)
    have b := (VBank.unit_linear (r:=r) P h₀ true).trans (Nat.mul_le_mul_left _ positions)
    exact (Nat.add_le_add a b).trans_eq (by ring)
  have floor : (n:ℝ)≤light r n ρ := by unfold light;exact le_add_of_nonneg_right (by positivity)
  have add : (VBank.upkeep P r n:ℝ)≤6*VBank.upkeepConstant P*light r n ρ :=
    le_trans (by exact_mod_cast total : (VBank.upkeep P r n:ℝ) ≤ 6*VBank.upkeepConstant P*n)
      (mul_le_mul_of_nonneg_left floor (by positivity))
  have one : 1≤light r n ρ := le_trans (by exact_mod_cast h₀ : (1:ℝ)≤n) floor
  unfold unitFee unit ordinary
  push_cast
  linarith only [one,add,single D q g,single D q h]

end Resident
end WMI.PivotCache.Rebase.Register

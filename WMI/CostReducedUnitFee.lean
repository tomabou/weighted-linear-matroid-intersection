import WMI.CostReducedPrimitiveFees
import WMI.PivotReverseMirrorStep

/-! Polynomial local fees independent of input n: native scalar pivot
buffer and right-priority mirror synchronization. -/
namespace WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.Packed WMI.StepTranspose
open WMI.PivotCache WMI.PivotCache.Bank WMI.PivotCache.TwinDual
open WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register

noncomputable section
variable {F : Type} [Field F] {q g h r k y j b : ℕ} {e : F ≃ Fin q} {η : ℝ}
variable {B : Twin.Engines e η g h}

def pivotC (q g : ℕ) := 3*(268+63*q+24*q*q)+3*g+100

theorem pivot_le (q g r k : ℕ) :
    ReverseEager.pivotUnit q g r (Seed.cols r k) 0≤pivotC q g*(w r k)^2 := by
  have a : 1≤w r k := by unfold w;omega
  have sq : w r k≤(w r k)^2 := by
    rw [pow_two]
    simpa using Nat.le_mul_of_pos_right (w r k) a
  have r₀ : r+1≤w r k := by unfold w;omega
  have c₀ : Seed.cols r k≤2*w r k := by unfold Seed.cols w;omega
  have p := (Rows.parts_le (n:=Seed.cols r k) (Nat.two_pow_pos 0)).trans c₀
  have s := Nat.sqrt_le_self r
  have H : (r+Rows.parts (Seed.cols r k) (2^0))*blockSize r≤3*(w r k)^2 := by
    rw [pow_two,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by unfold blockSize;omega)
  have z : 2*(g+32)+8+(Bank.probeBill g r+1)≤(3*g+100)*(w r k)^2 := by
    unfold Bank.probeBill
    rw [Twin.Spill.position_length]
    have T := Nat.mul_le_mul_left 6 (s.trans ((Nat.le_succ r).trans (r₀.trans sq)))
    have u : 1≤(w r k)^2 := a.trans sq
    rw [show (3*g+100)*(w r k)^2=6*(w r k)^2+((3*g+94)*(w r k)^2) by ring]
    have R := Nat.le_mul_of_pos_right (3*g+94) u
    omega
  unfold ReverseEager.pivotUnit pivotC
  calc
    _ = (268+63*q+24*q*q)*((r+Rows.parts (Seed.cols r k) (2^0))*blockSize r)+
        (2*(g+32)+8+(probeBill g r+1)) := by ring
    _ ≤ (268+63*q+24*q*q)*(3*w r k^2)+(3*g+100)*w r k^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ H) z
    _ = _ := by ring

def syncC (B : Twin.Engines e η g h) := VBank.portFee B+2*q+28+2*h+83+12+7*q

theorem sync_le (B : Twin.Engines e η g h) (r k : ℕ) :
    ReverseMirror.Place.syncFee B r≤syncC B*(w r k)^2 := by
  have hr : r≤w r k := by unfold w;omega
  have one : 1≤w r k := by unfold w;omega
  have X : w r k≤(w r k)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ one
  unfold ReverseMirror.Place.syncFee ReverseMirror.Place.setupFee ReverseMirror.regular
    ReverseMirror.appendTicks syncC
  calc
    _ ≤ VBank.portFee B+2*q+28+2*h+83+(12+7*q)*(w r k)^2 := by
      have := Nat.mul_le_mul_left (12+7*q) (hr.trans X)
      omega
    _ ≤ _ := by
      rw [show (VBank.portFee B+2*q+28+2*h+83+12+7*q)*(w r k)^2 =
          (VBank.portFee B+2*q+28+2*h+83)*(w r k)^2+(12+7*q)*(w r k)^2 by ring]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (one.trans X)) _

def unitC (B : Twin.Engines e η g h) := 69+pivotC q g+pivotC q h+4*VBank.upkeepConstant B+syncC B

theorem unit_le (B : Twin.Engines e η g h) (hr : 0<r) (rk : r≤k) :
    Resident.unitFee B r k 0+ReverseMirror.Place.syncFee B r≤(unitC B:ℝ)*(w r k:ℝ)^2 := by
  have positive := hr.trans_le rk
  have w₁ : 1≤w r k := by unfold w;omega
  have W : w r k≤(w r k)^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ w₁
  have c₀ : Seed.cols r k≤2*w r k := by unfold Seed.cols w;omega
  have U₀ := (VBank.unit_linear (r:=r) B positive false).trans
    (Nat.mul_le_mul_left _ (c₀.trans (Nat.mul_le_mul_left _ W)))
  have U₁ := (VBank.unit_linear (r:=r) B positive true).trans
    (Nat.mul_le_mul_left _ (c₀.trans (Nat.mul_le_mul_left _ W)))
  unfold Resident.unitFee
  have T : unit B r k 0 8+VBank.upkeep B r k+ReverseMirror.Place.syncFee B r≤unitC B*w r k^2 := by
    have P₀ := pivot_le q g r k
    have P₁ := pivot_le q h r k
    have P₂ := sync_le B r k
    have C : 69≤69*w r k^2 := Nat.le_mul_of_pos_right 69 (w₁.trans W)
    unfold unitC unit VBank.upkeep
    simp only [Nat.add_mul]
    rw [show 4*VBank.upkeepConstant B*w r k^2 =
      VBank.upkeepConstant B*(2*w r k^2)+VBank.upkeepConstant B*(2*w r k^2) by ring]
    omega
  exact_mod_cast T

end
end WMI.Cost.WideOuter.Reduced.PrimitiveFee


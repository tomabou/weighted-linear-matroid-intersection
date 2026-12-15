import WMI.GXCompactReload
import WMI.PivotTwinVCharge

/-! Scalar retained-dictionary funding: no packed full-case estimate is
used. Every bound scales at most cubically in the actual compact
width, plus a linear original-word factor for integer price scans. -/
namespace WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.Packed
open WMI.PivotCache WMI.PivotCache.Bank WMI.PivotCache.TwinDual
open WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.GX WMI.GX.Net.Priority

noncomputable section
variable {F : Type} [Field F] {q g h r k y j b : ℕ} {e : F ≃ Fin q} {η : ℝ}
variable {B : Twin.Engines e η g h}

def w (r k : ℕ) := k+r+1

theorem refresh (q r k : ℕ) :
    CrossBlock.refreshCharge q r (Seed.cols r k) 0≤630*q*(w r k)^2 := by
  have h₀ : r≤w r k := by unfold w;omega
  have h₁ : Seed.cols r k≤2*w r k := by unfold Seed.cols w;omega
  have m := Nat.mul_le_mul h₀ h₁
  have z : 1≤w r k := by unfold w;omega
  have P := Nat.le_mul_of_pos_right (w r k) z
  have T : r*Seed.cols r k+r+Seed.cols r k+1≤6*(w r k)^2 := by
    simp only [pow_two]
    nlinarith only [m,h₀,h₁,z,P]
  unfold CrossBlock.refreshCharge StepTranspose.Planes.costPlane
  simp only [pow_zero,Nat.div_one,Nat.zero_add,Nat.mul_one]
  calc
    _ ≤ q*(105*(6*w r k^2)) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left 105 T)
    _ = _ := by ring

def cheap (B : Twin.Engines e η g h) (y j : ℕ) :=
  8000+20*B.reserve+20*g+20*h+20*y+20*j+
    2000*q+300*q*q+4*VBank.upkeepConstant B

theorem admin (B : Twin.Engines e η g h) (y j r k : ℕ) :
    Resident.admin B r k y j ≤ (cheap B y j:ℝ)*w r k := by
  have t : 0<w r k := by unfold w;omega
  have aux := Nat.mul_le_mul_right (w r k)
    (show 7000+20*B.reserve+20*y+20*j≤cheap B y j by unfold cheap;omega)
  have H : Register.overhead B.reserve 8 y j r k+2≤cheap B y j*w r k := by
    unfold Register.overhead Stage.eventMax Register.cost
    have fix := Nat.le_mul_of_pos_right (7000+20*B.reserve+20*y+20*j) t
    have rate : 7000*w r k≤(7000+20*B.reserve+20*y+20*j)*w r k := by
      exact Nat.mul_le_mul_right _ (by omega)
    have both : 3500*w r k+(3500+20*B.reserve+20*y+20*j)≤(7000+20*B.reserve+20*y+20*j)*w r k := by
      have v := Nat.le_mul_of_pos_right (3500+20*B.reserve+20*y+20*j) t
      rw [show (7000+20*B.reserve+20*y+20*j)*w r k =
        3500*w r k+(3500+20*B.reserve+20*y+20*j)*w r k by ring]
      exact Nat.add_le_add_left v _
    unfold w at *
    have hx : (Register.layout).length=6 := rfl
    have hy : (Register.update .win).length≤20 := by decide
    omega
  unfold Resident.admin
  exact_mod_cast H

theorem higher (B : Twin.Engines e η g h) (x : Bool) (hr : 0<r) (dη : η≤1) :
    dues B r k 0 x ≤ (2*B.D x+3*(g+h)+130+630*q)*(w r k:ℝ)^3 := by
  have X : (1:ℝ)≤w r k := by
    have H : 0<w r k := by unfold w;omega
    exact_mod_cast H
  have R : (1:ℝ)≤r := by exact_mod_cast hr
  have hrW : (r:ℝ)≤w r k := by exact_mod_cast (show r≤w r k by unfold w;omega)
  have kW : (Seed.cols r k:ℝ)≤2*w r k := by exact_mod_cast (show Seed.cols r k≤2*w r k by unfold Seed.cols w;omega)
  have ηb : (r:ℝ)^(1+η)≤(r:ℝ)^2 := by
    rw [←Real.rpow_natCast (r:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le R (by norm_num; linarith)
  have cap := pow_le_pow_left₀ (by positivity : 0≤(r:ℝ)) hrW 2
  have D₀ := B.pos x
  have h₀ : B.D x*(Seed.cols r k:ℝ)*(r:ℝ)^(1+η)≤2*B.D x*(w r k:ℝ)^3 := by
    calc
      _ ≤ B.D x*(2*w r k)*((w r k:ℝ)^2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left kW D₀.le) (ηb.trans cap) (by positivity) (by positivity)
      _ = _ := by ring
  have eq : (w r k:ℝ)^2≤(w r k:ℝ)^3 := pow_le_pow_right₀ X (by decide)
  have h₁ : (CrossBlock.refreshCharge q r (Seed.cols r k) 0:ℝ)≤630*q*(w r k:ℝ)^3 :=
    (by exact_mod_cast refresh q r k : (CrossBlock.refreshCharge q r (Seed.cols r k) 0:ℝ)≤630*q*(w r k:ℝ)^2).trans
      (mul_le_mul_of_nonneg_left eq (by positivity))
  have g₀ : (Twin.side g h x:ℝ)≤g+h := by
    exact_mod_cast (show Twin.side g h x≤g+h by cases x <;> simp [Twin.side])
  have g₁ : (3*(Twin.side g h x)+130:ℝ)≤(3*(g+h)+130:ℝ)*(w r k:ℝ)^3 :=
    (by linarith only [g₀] : (3*(Twin.side g h x)+130:ℝ)≤3*(g+h)+130).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ X))
  unfold dues ReverseEager.flushUnit
  simp only [pow_zero,Nat.cast_one,div_one]
  push_cast at h₀ ⊢
  linarith only [h₀,h₁,g₁,
    show (2*B.D x+3*((g:ℝ)+h)+130+630*q)*(w r k:ℝ)^3=
      2*B.D x*(w r k:ℝ)^3+(3*((g:ℝ)+h)+130)*(w r k:ℝ)^3+630*q*(w r k:ℝ)^3 by ring]

end
end WMI.Cost.WideOuter.Reduced.PrimitiveFee


import WMI.PivotAxisFees

/-! # Every mirror and numerical guard charged against its own actual clock -/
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


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

open WMI.StepTranspose WMI.Packed
variable {ρ σ κ : ℝ} {c : ℕ}

namespace Fare
noncomputable section


open ReverseMirror.Place

def pair (P : Engines e η g h) := Resident.ordinary P + setupFee P + 2*h+95+7*q

theorem pair_le (P : Engines e η g h) (D : Dyadic r n H ρ) :
    unitFee P r n H≤pair P*light r n ρ := by
  have a := (normal_rate P D.pos).trans (Nat.mul_le_mul_left _ D.width)
  have z := (Nat.cast_le (α:=ℝ)).mpr a
  rw [Nat.cast_mul] at z
  have b := z.trans (mul_le_mul_of_nonneg_left (mono D).2.1 (Nat.cast_nonneg _))
  have h := Resident.pair D P
  unfold Resident.unitFee at h
  unfold unitFee pair
  push_cast at b ⊢
  linarith only [h,b]

def patch (q h : ℕ) := 6*(2*h+121+14*q+420*q)

theorem rebuild (P : Engines e η g h) (D : Dyadic r n H ρ) :
    (ReverseMirror.rebuildFee q h r (Seed.cols r n) H:ℝ)≤patch q h*L r*heavy r n ρ := by
  have x := (Nat.cast_le (α:=ℝ)).mpr (reset_rate P D.pos
    (D.lanes.trans D.width) D.lanes D.width)
  push_cast at x
  have j : (H:ℝ)+1≤L r := by unfold L; exact_mod_cast D.level
  have y := (le_div_iff₀ (show 0<(2:ℝ)^H by positivity)).mpr x
  refine y.trans ?_
  rw [div_eq_mul_one_div]
  have l := mul_le_mul_of_nonneg_left D.ratio
    (show 0≤3*(2*(h:ℝ)+121+14*q+420*q)*n*r*(H+1) by positivity)
  refine l.trans ?_
  have h₀ := D.nonneg
  have a := mul_le_mul_of_nonneg_right j
    (by positivity : 0≤3*(2*(h:ℝ)+121+14*q+420*q)*n*r*(2*ρ))
  have b := mul_nonneg (show 0≤L r by have := L_ge r;linarith)
    (show 0≤(6:ℝ)*(2*h+121+14*q+420*q)*n by positivity)
  unfold patch heavy
  push_cast
  linarith only [a,b]

def freshCost (P : Engines e η g h) := setupFee P+patch q h

theorem restore (P : Engines e η g h) (D : Dyadic r n H ρ) :
    (bootFee P r n H:ℝ) ≤ freshCost P * L r * heavy r n ρ := by
  have b : bootFee P r n H ≤ setupFee P+ReverseMirror.rebuildFee q h r (Seed.cols r n) H := by
    unfold bootFee ReverseMirror.rebuildFee; omega
  have h₀ := (mono D).1.trans (SortedStep.fill D)
  have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (setupFee P)) h₀
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr b
  unfold freshCost
  rw [Nat.cast_add] at h₂ ⊢
  linarith only [h₁,h₂,rebuild P D]

def due (P : Engines e η g h) (x : Bool) :=
  6*P.D x+((3*Twin.side g h x+130:ℕ):ℝ)+2520*q

theorem due_le (P : Engines e η g h) (x : Bool)
    (D : Dyadic r n H ρ) (ratio : (r:ℝ)^η/(2:ℝ)^H≤2*ρ) :
    dues P r n H x ≤ due P x*L r*heavy r n ρ := by
  have r0 := D.pos
  have n0 := D.width
  have z : (Seed.cols r n:ℝ)≤3*n := by exact_mod_cast (by unfold Seed.cols;omega : Seed.cols r n≤3*n)
  have q0 := P.pos x
  have a : P.D x*Seed.cols r n*(r:ℝ)^(1+η)/(((2:ℕ)^H:ℕ):ℝ) ≤ 6*P.D x*L r*heavy r n ρ := by
    have rpos : 0<(r:ℝ) := by exact_mod_cast r0
    rw [Real.rpow_add rpos,Real.rpow_one]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [show P.D x*Seed.cols r n*((r:ℝ)*r^η)/2^H =
      P.D x*Seed.cols r n*r*((r:ℝ)^η/2^H) by ring]
    have h0 := D.nonneg
    have y := mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left z q0.le) (Nat.cast_nonneg (α:=ℝ) r)) ratio
      (by positivity) (by positivity)
    have j := mul_le_mul_of_nonneg_right (L_ge r)
      (show 0≤(6:ℝ)*P.D x*heavy r n ρ by unfold heavy;positivity)
    unfold heavy at j ⊢
    linarith only [y,j,show 0≤P.D x*n by positivity]
  have b := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (3*Twin.side g h x+130))
    ((mono D).1.trans (SortedStep.fill D))
  unfold dues ReverseEager.flushUnit due
  linarith only [a,b,Resident.refresh_charge D q]

def reset (P : Engines e η g h) := due P false+due P true+patch q h

theorem full (P : Engines e η g h) (D : Dyadic r n H ρ)
    (ratio : (r:ℝ)^η/(2:ℝ)^H≤2*ρ) :
    fullFee P r n H ≤ reset P*L r*heavy r n ρ := by
  unfold fullFee reset
  linarith only [due_le P false D ratio,due_le P true D ratio,rebuild P D]

theorem border (P : Engines e η g h) (D : Dyadic r n H ρ)
    (ratio : (r:ℝ)^η/(2:ℝ)^H≤2*ρ) :
    boundaryFee P r n H 8≤(reset P+56)*L r*heavy r n ρ := by
  have x := full P D ratio
  have y := (mono D).1.trans (SortedStep.fill D)
  have a := Nat.cast_nonneg (α:=ℝ) (ReverseMirror.rebuildFee q h r (Seed.cols r n) H)
  unfold fullFee at x
  unfold boundaryFee forceFee
  norm_num
  linarith only [x,y,a]

end
end Fare

end Axis
end WMI.PivotCache.Rebase.Register

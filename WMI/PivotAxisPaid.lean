import WMI.PivotAxisCover

/-! # One dimension-independent coefficient for the actual native controller. -/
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


def ceiling (P : Engines e η g h) (y j c Q d : ℕ) (κ : ℝ) : ℝ :=
  max (max (max 1 (5*κ)) (max (control P y j:ℝ) (pair P:ℝ)))
    (max (max (reset P) (restart P y j c Q))
      (max (initial P d Q) (max (arm P y j .boot:ℝ) (post P:ℝ))))

theorem ceiling_one (P : Engines e η g h) (y j c Q d : ℕ) (κ : ℝ) :
    1≤ceiling P y j c Q d κ :=
  le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

def factor (P : Engines e η g h) (r y j c Q d : ℕ) (κ : ℝ) :=
  ceiling P y j c Q d κ*L r^3

theorem paid (P : Engines e η g h) (D : Dyadic r n H ρ) (y j c Q d : ℕ)
    (k₀ : 0≤κ) (ratio : (r:ℝ)^η/(2:ℝ)^H≤2*ρ) :
    Paid P r n d H Q y j c (κ*L r^3*light r n ρ) ρ (factor P r y j c Q d κ) := by
  let V := ceiling P y j c Q d κ
  let W := factor P r y j c Q d κ
  have u : 1≤V := ceiling_one P y j c Q d κ
  have r₀ := L_ge r
  have s : 0≤V := by linarith only [u]
  have v : L r≤L r^3 := le_self_pow₀ r₀ (by decide)
  have big : V*L r≤W := mul_le_mul_of_nonneg_left v s
  have keep : V≤W := le_trans (le_mul_of_one_le_right s r₀) big
  have base : 0≤W := s.trans keep
  have f : 0≤L r := by linarith only [r₀]
  have lifted {x : ℝ} (lt : x≤V) : x*L r≤W :=
    (mul_le_mul_of_nonneg_right lt f).trans big
  have hl : 0≤light r n ρ := (Nat.cast_nonneg _).trans (mono D).2.1
  have hh : 0≤heavy r n ρ := (Nat.cast_nonneg _).trans (mono D).2.2.1
  have light_le : light r n ρ≤light r (n+r) ρ := by
    have x := D.nonneg
    unfold light;gcongr <;> exact Nat.le_add_right _ _
  have heavy_le : heavy r n ρ≤heavy r (n+r) ρ := by
    have x := D.nonneg
    unfold heavy;gcongr <;> exact Nat.le_add_right _ _
  have controlCost : (control P y j:ℝ)≤V :=
    le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have trialCost : 5*κ≤V := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have guardCost : (pair P:ℝ)≤V := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have dueCost : reset P≤V := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have resCost : restart P y j c Q≤V :=
    le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have setupCost : initial P d Q≤V :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have armCost : (arm P y j .boot:ℝ)≤V :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have endCost : (post P:ℝ)≤V :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have n₀ := D.nonneg
  refine ⟨by positivity,⟨n₀,base,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · unfold admin;positivity
  · unfold unitFee;positivity
  · unfold fixedFee
    have f₀ := dues_nn P r n H false
    have f₁ := dues_nn P r n H true
    unfold boundaryFee forceFee reorderFee SortedStep.updateFee SortedStep.allowance Export.multiplier heavy
    positivity
  · exact (control_le P D y j).trans (mul_le_mul (controlCost.trans keep) light_le hl base)
  · rw [show 5*(κ*L r^3*light r n ρ)=5*κ*L r^3*light r n ρ by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right trialCost (by positivity)) light_le hl base
  · exact (pair_le P D).trans (mul_le_mul (guardCost.trans keep) light_le hl base)
  · exact (full P D ratio).trans (mul_le_mul (lifted dueCost) heavy_le hh base)
  · exact (restart_le P D y j c Q ratio).trans (mul_le_mul (lifted resCost) heavy_le hh base)
  · exact (initial_le P D d Q).trans
      (mul_le_mul_of_nonneg_right (lifted setupCost) (mul_nonneg (Nat.cast_nonneg _) hl))
  · exact (arm_le P D y j .boot).trans (mul_le_mul_of_nonneg_right (lifted armCost) hh)
  · exact (post_le P D).trans (mul_le_mul_of_nonneg_right (endCost.trans keep) hh)

end
end Fare

noncomputable def measured [DecidableEq F] {setup left right : Cmd} {ha : A.admissible d}
    (S : Settings P r n d b H Q y j c setup left right ((r:ℝ)^η/Full.lanes n r Q))
    (k₀ : 0≤κ) (Y : TrialsReady P ha hb y j setup left right
      (κ*L r^3*light r n ((r:ℝ)^η/Full.lanes n r Q))) :
    Outer.Kernel (fun x=>e x) ha b (code P Q y j setup left right) η (Full.lanes n r Q)
      ((102*L r)*Fare.factor P r y j c Q d κ) :=
  driver (ha:=ha) S Y
    (Fare.paid P S.dyadic y j c Q d k₀ (by
      rw [S.site.height]
      exact Resident.rounding S.dyadic.pos n Q η))

end Axis
end WMI.PivotCache.Rebase.Register

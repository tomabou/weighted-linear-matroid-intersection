import WMI.PivotAxisTariff

/-! # Native control and the shared scaling coefficient. -/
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


def control (P : Engines e η g h) (y j : ℕ) :=
  3*P.reserve+cost P.reserve y j .win+2500

theorem control_le (P : Engines e η g h) (D : Dyadic r n H ρ) (y j : ℕ) :
    admin P r n y j ≤ control P y j * light r n ρ := by
  have k := Nat.le_mul_of_pos_right (3*P.reserve+cost P.reserve y j .win+220) (D.pos.trans_le D.width)
  have c : overhead P.reserve 8 y j r n + 2≤control P y j*n := by
    unfold overhead Stage.eventMax control
    have := D.width
    linarith only [k,this,D.pos]
  have hc := (Nat.cast_le (α:=ℝ)).mpr c
  rw [Nat.cast_mul] at hc
  unfold admin
  exact le_trans (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hc)
    (mul_le_mul_of_nonneg_left (mono D).2.1 (Nat.cast_nonneg _))

def post (P : Engines e η g h) := P.reserve+223

theorem post_le (P : Engines e η g h) (D : Dyadic r n H ρ) :
    (fee P r n:ℝ) ≤ post P * heavy r n ρ := by
  have c : fee P r n ≤ post P * n := by
    have k := Nat.le_mul_of_pos_right (P.reserve+191) (D.pos.trans_le D.width)
    unfold fee Rebase.Export.ticks post
    linarith only [k,D.width]
  have hc := (Nat.cast_le (α:=ℝ)).mpr c
  rw [Nat.cast_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (mono D).2.2.1 (Nat.cast_nonneg _))

def basic (P : Engines e η g h) (y j : ℕ) (mode : Mode) :=
  Cold.Meta.ticks g h (PlaceFixed.edge P)+g+h+177+cost P.reserve y j mode

def arm (P : Engines e η g h) (y j : ℕ) (mode : Mode) :=
  basic P y j mode+2*(2520*q)+freshCost P

theorem arm_le (P : Engines e η g h) (D : Dyadic r n H ρ) (y j : ℕ) (mode : Mode) :
    (activateFee P r n H y j mode:ℝ) ≤ arm P y j mode * L r * heavy r n ρ := by
  have c : Cold.Meta.ticks g h (PlaceFixed.edge P) + (2*8+g+h+129) +
      cost P.reserve y j mode+ResetMask.length r (n+r) ≤ basic P y j mode*n := by
    have p := Nat.le_mul_of_pos_right
      (Cold.Meta.ticks g h (PlaceFixed.edge P)+g+h+155+cost P.reserve y j mode)
        (D.pos.trans_le D.width)
    unfold basic ResetMask.length
    linarith only [p,D.width]
  have a := (Nat.cast_le (α:=ℝ)).mpr c
  rw [Nat.cast_mul] at a
  have f := a.trans (mul_le_mul_of_nonneg_left (SortedStep.fill D) (Nat.cast_nonneg _))
  have b := restore P D
  have d := Resident.refresh_charge D q
  unfold activateFee Register.activateFee dualCost Cold.fee arm
  push_cast at b d f ⊢
  linarith only [b,d,f]

def restart (P : Engines e η g h) (y j c Q : ℕ) :=
  reset P+56+update P c Q+freshCost P+((P.reserve+54:ℕ):ℝ)+arm P y j .miss

theorem restart_le (P : Engines e η g h) (D : Dyadic r n H ρ) (y j c Q : ℕ)
    (ratio : (r:ℝ)^η/(2:ℝ)^H≤2*ρ) :
    fixedFee P r n H y j (reorderFee P c Q H r n ρ)≤
      restart P y j c Q* L r * heavy r n ρ := by
  have a := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (P.reserve+54))
    ((mono D).1.trans (SortedStep.fill D))
  have aa := arm_le P D y j .miss
  have b := border P D ratio
  have c₁ := update_le P D c Q
  have l := restore P D
  unfold fixedFee restart
  rw [show P.reserve+50+4=P.reserve+54 by omega,Nat.cast_add]
  linarith only [a,aa,b,c₁,l]

end
end Fare

end Axis
end WMI.PivotCache.Rebase.Register

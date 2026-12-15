import WMI.PivotAxisPaid

/-! # Raising the local clock to the chosen global integer tariff
The command, ready/post states, and concrete trace are unchanged. -/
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

variable [DecidableEq F] {setup left right : Cmd} {ha : A.admissible d} {M : ℕ}

theorem scaled (P : Engines e η g h) (S : Settings P r n d b H Q y j c setup left right
      ((r:ℝ)^η/Full.lanes n r Q))
    (k₀ : 0≤κ) (Y : TrialsReady P ha hb y j setup left right
      (κ*L r^3*light r n ((r:ℝ)^η/Full.lanes n r Q)))
    (hM : 102*Fare.ceiling P y j c Q d κ≤(M:ℝ)) (hp : 4≤p) :
    Nonempty (Outer.Kernel e ha b (code P Q y j setup left right) η (Full.lanes n r Q)
      ((M:ℝ)*L r^p)) := by
  let W := measured (ha:=ha) S k₀ Y
  have hl := L_ge r
  have hc := Fare.ceiling_one P y j c Q d κ
  have a : 0 < (102*L r)*Fare.factor P r y j c Q d κ := by
    unfold Fare.factor
    have : 0 < Fare.ceiling P y j c Q d κ := lt_of_lt_of_le zero_lt_one hc
    have := L_pos r
    positivity
  have bound : (102*L r)*Fare.factor P r y j c Q d κ ≤ (M:ℝ)*L r^p := by
    rw [show (102*L r)*Fare.factor P r y j c Q d κ=
        (102*Fare.ceiling P y j c Q d κ)*L r^4 by unfold Fare.factor;ring]
    exact mul_le_mul hM (pow_le_pow_right₀ hl hp) (pow_nonneg (zero_le_one.trans hl) _) (Nat.cast_nonneg _)
  refine ⟨⟨W.Ready,W.Closed,W.first,W.resume,?_⟩⟩
  intro i m s h hr
  obtain ⟨t,k,R,run,ctr,po,fin,pay⟩ := W.executeScale h hr
  refine ⟨t,k,R,run,ctr,po,fin,pay.trans (mul_le_mul_of_nonneg_right bound ?_)⟩
  by_contra! neg
  exact (not_lt.mpr ((Nat.cast_nonneg k).trans pay)) (mul_neg_of_pos_of_neg a neg)


end Axis
end WMI.PivotCache.Rebase.Register

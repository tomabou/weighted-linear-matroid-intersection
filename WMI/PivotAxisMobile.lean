import WMI.PivotAxisSettings
import WMI.SearchPriceAxisTrials

/-! # The ordinary aspect at the outer code's actual word width

All tuning parameters precede the dimensions. Only the actual live
archive-to-geometry producer and its measured per-trial ledger are
parameters to `ordinary`; no state-machine operation, solver result,
or transcript is supplied to the fixed instruction sequence. -/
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

open WMI.Search.Build WMI.Search.Build.TrialRate WMI.Search.Build.Rebase
noncomputable section
variable {time preFactor : ℝ} {pre : Cmd} {spare cw : ℕ}

def ordinaryCode (P : Engines e η g h) (Q y j : ℕ) (pre left right : Cmd) :=
  code P Q y j (prepare pre) (probeLeft e left) (probeRight e right)

def ordinarySpare (P : Engines e η g h) (Q y j : ℕ) (pre left right : Cmd) :=
  spareCost P Q y j (prepare pre) (probeLeft e left) (probeRight e right)

def ordinaryTime (P : Engines e η g h) (d Q y j cw : ℕ) (time preFactor : ℝ) :=
  102*Fare.ceiling P y j (widthPay cw Q) Q d (preFactor+2*ordinaryFactor q cw Q time)

def Deploy (P : Engines e η g h) (d Q y j cw : ℕ) (pre left right : Cmd)
    (time preFactor : ℝ) :=
  ∀ {r n} {A : Problem F r n} (ha : A.admissible d), 2≤r → Full.Mode n r Q →
    ∀ hb : 2^depth r n Q ≤ wordBits cw n, MobileStages P ha hb y j Q pre left right time preFactor

theorem ordinary (P : Engines e η g h) (hg : 9≤g) (hη : 0≤η) (hy : P.reserve+3≤y)
    (ht : 0≤time) (hpre : 0≤preFactor)
    (pad : ordinarySpare P Q y j pre left right≤spare) (text : Program)
    (hp : 4≤p)
    (hM : ordinaryTime P d Q y j (WMI.Cold.factor text q d (Unified.workExp d Q spare))
       time preFactor ≤ (M:ℝ))
    (Y : Deploy P d Q y j (WMI.Cold.factor text q d (Unified.workExp d Q spare))
        pre left right time preFactor)
    (ha : A.admissible d) (hr : 2≤r) (mode : Full.Mode n r Q) :
    let b := wordBits (WMI.Cold.factor text q d (Unified.workExp d Q spare)) n
    Nonempty (Outer.Kernel e ha b (ordinaryCode P Q y j pre left right) η
      (Full.lanes n r Q) ((M:ℝ)*L r^p)) := by
  intro b
  let cw := WMI.Cold.factor text q d (Unified.workExp d Q spare)
  have dims := settings P ha hg hη hy mode
    (setup:=prepare pre) (left:=probeLeft e left) (right:=probeRight e right) pad text
  have hb : 2^depth r n Q≤b := dims.site.space.hB
  have cap : TrialsReady P ha hb y j (prepare pre) (probeLeft e left) (probeRight e right)
      (trialConstant q cw Q r n time preFactor η) :=
    MobileStages.trials (ha:=ha) (cw:=cw) (Y ha hr mode hb) hη ht hpre dims.site.width le_rfl rfl mode
  have kn : 0≤preFactor+2*ordinaryFactor q cw Q time := by
    unfold ordinaryFactor chargedFactor coefficientRate ordinaryCoefficient
    positivity
  exact scaled P (ha:=ha) dims kn cap hM hp

end

end Axis
end WMI.PivotCache.Rebase.Register

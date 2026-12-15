import WMI.SearchPriceAmbientWork
import WMI.PivotAxisTrials

/-! The per-cap packed tariff is exposed to the exact scale service.
The provider is for the real archived state (not arbitrary input
matrices or a single selected cap), using the reducer's board layout. -/
namespace WMI.PivotCache.Rebase.Register.Axis
open WMI.RAM WMI.Search WMI.Search.Build WMI.Search.Build.Rebase WMI.Search.Build.TrialRate WMI.Search.Cut
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Contract WMI.Cost
open WMI.Packed WMI.PivotCache.Bank WMI.Cost.Trace
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] {b r n d q g j y H Q cw : ℕ}
    {A : Problem F r n} {e : F ≃ Fin q} {η time preFactor : ℝ} {P : Engines e η g j}
    {ha : A.admissible d} {hb : 2^H≤b} {preflight left right : Cmd}

abbrev probeLeft (e : F ≃ Fin q) := Gather.Numeric.command false e
abbrev probeRight (e : F ≃ Fin q) := Gather.Tall.probe e

/-- Data of the *same* real dynamic loop that supplies `Stage.Launch`
and its physical frame. Each trial's ledger independently concerns its
own active cap and archived roots. -/
def MobileStages (P : Engines e η g j) (_ha : A.admissible d) (hb : 2^H≤b)
    (y jf Q : ℕ) (preflight left right : Cmd) (time preFactor : ℝ) :=
  ∀ {i} {m : Match A d (i+1)} {orig perm} {u : Solver.Phase m} {B s},
    Active m → Live (plain P m b H) orig (VBank.Z P r n H perm) hb y jf u B s →
    Aligned P u B s hb perm → 0<u.state.deficit →
    ∀ t, Generic.QueueStart P (VBank.Z P r n H perm) s t →
      ∃ (D : Map b) (base queue : ℕ) (pre : ℕ→ℕ),
        Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n)
          (keybase r n) (ptr y n) (D.dynamic u (s.reg 141).val (ptr y n) base queue e left right pre)
          (prepare preflight) (probeLeft e left) (probeRight e right) ∧
        ∀ h, 0<h → h≤r →
          Nonempty (MobileLedger (u : Priority.Stage _ _ _) D e left right
            (s.reg 141).val base h H time η) ∧
          (pre h:ℝ) ≤ preFactor*L r^3*light r n (density n r Q η)

theorem MobileStages.trials (M : MobileStages P ha hb y jf Q preflight left right time preFactor)
    (hη : 0≤η) (ht : 0≤time) (p0 : 0≤preFactor) (big : 1<b) (bits : b≤wordBits cw n)
    (depthEq : H=depth r n Q) (mode : Full.Mode n r Q) :
    TrialsReady P ha hb y jf (prepare preflight) (probeLeft e left) (probeRight e right)
      (trialConstant q cw Q r n time preFactor η) := by
  intro i m orig perm u B s act live order nef t arch
  obtain ⟨D,base,queue,pre,go,meter⟩ := M act live order nef t arch
  refine ⟨_,go,?_⟩
  intro h h0 hi
  obtain ⟨⟨X⟩,preB⟩ := meter h h0 hi
  have width : u.q.labels.length≤2*n := by rw [live.ready.phase.labels,Solver.length];have := ha.2.1;omega
  exact MobileLedger.ordinary D e left right (s.reg 141).val (ptr y n) base queue pre X
    hη ht big bits depthEq ha.2.1 mode width p0 preB

end
end WMI.PivotCache.Rebase.Register.Axis

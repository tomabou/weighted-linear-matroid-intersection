import WMI.SearchPreflightLaunch
import WMI.SearchPreflightSource
import WMI.SearchPreflightDisplaced
import WMI.GXCompactSource
import WMI.SearchClinicReady

/-! Canonical weighted-epoch preflight in the ordinary and retained
cases. Its journal is derived from the actual word, not from a maximum
future accepted cap or from a separately prepared tape. -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Cost WMI.Contract WMI.Packed.Walk WMI.Search WMI.Search.Cut WMI.Search.Trials
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Lane
open WMI.PivotCache.Seed WMI.PivotCache.TwinDual WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.Search.Build.Rebase WMI.Search.Build.Rebase.DynamicLayout
open WMI.Search.Build.Band WMI.Search.Gather WMI.Search.Build WMI.Search.Build.TrialRate

variable {K E : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {b r n q γ γ' H p arc lo g y e exp cw : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Stage c E E} {enc : K ≃ Fin q} {η time : ℝ}
variable {P : Engines enc η γ γ'} {hb : 2^H≤b}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)} {ρ : Equiv.Perm (Fin r)}
variable {Bk : Twin.Book K r n} {perm : Shift r n}
variable {mul : Cmd} {s t : State b} {f : V E r → Bool}
noncomputable section

/-- Remaining device-independent geometry facts in the native epoch
are normalized from the same reduced width and original word. -/
theorem native_prices (r n : ℕ) : Clinic.pay r n=phaseClock r n+headerCeiling 640 r n := rfl

set_option maxHeartbeats 2500000 in
theorem native_trial (S : Base P H hb perm A Bk π σ ρ s) (M : Resident A Bk f π σ s)
    (ar : Generic.QueueStart P (VBank.Z P r n H perm) s t)
    (src : Generic.Source A t n lo (ptr y n))
    (hL : 2^H≤n+2) (hn : r≤n) (hy : 1≤y)
    (span : Radix.baseBits (2*cols r n)*8≤b) (low : P.cell n+5+(n+r+r)≤ptr y n)
    (width : wordBits (DynamicLayout.degree g y+2) (Window b r n)≤b)
    (panel :
      let arc := ptr y n+3*r
      let queue := Generic.highQueue b
      let keys := cutAt A Bk f M.stored.labels
      let twins := BandTwin.twin S.shape enc hb g (arc+5) keys
        (fun i => (Bk.cache i).history.length) time η
      let D := BandTwin.layout S.shape enc hb g (arc+5) keys (fun i => (Bk.cache i).history.length) time η
      let J := D.dynamic A lo (ptr y n) (arc+5) queue enc mul mul
        (fees (fun _ => cost P g r n b) (fun _ => Clinic.pay r n+28))
      Fits D J (mass r (Keys r n)) →
      PanelPhase P A π ρ Bk (VBank.Z P r n H perm) D mul mul (panels q (enc 0).val)
        H (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n)
        (mass r (Keys r n)) (ptr y n) (arc+5) queue lo (fun _ => cost P g r n b)
        (fun _ => Clinic.pay r n+28) (Loaded P H hb g perm A Bk π σ ρ J (ptr y n) arc lo keys twins)) :
    Nonempty (CanonicalTrial P A t hb n lo y g 640 g (fun i => (Bk.cache i).history.length)
      (assembled P g) mul mul time) := by
  have labels := M.stored.labels
  have K : n≤Window b r n := by unfold Window Keys Seed.cols;omega
  have C : Keys r n≤Window b r n := Nat.le_add_right _ _
  have bit : b≤Window b r n := Nat.le_add_left _ _
  have geom := queue_bounds src.hr hn K C bit src.bits hy width
  have pad : Stage.eventMax r A.q.labels.length≤mass r (Keys r n) := by rw [labels];exact mass_event r n
  exact archive_trial S M ar hL rfl rfl span low geom.1 src.head src.dest src.cur src.bound src.room
    pad src.bits src.hr src.width src.seed src.tags src.clock src.args src.resident
    (fun _ => (native_prices r n).le) panel

end
end WMI.PivotCache.Rebase.Register.Preflight

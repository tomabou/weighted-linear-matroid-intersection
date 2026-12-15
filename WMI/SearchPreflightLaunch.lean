import WMI.SearchPreflightFinish
import WMI.GXPreflightHigh
import WMI.SearchPriceCanonicalTrial
import WMI.SearchPriceTrialClock
import WMI.SearchPriceTrialShape

/-! Programmer-facing bridge for a cap-local panel pass. The classifier,
imprint and register epilogue execute in sequence on each retry. -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Packed.Walk WMI.Cost WMI.Search WMI.Search.Cut WMI.Search.Trials WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Lane
open WMI.PivotCache.Seed WMI.PivotCache.TwinDual WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.Search.Build.Rebase WMI.Search.Build.Rebase.DynamicLayout
open WMI.Search.Build.Band WMI.Search.Gather WMI.Search.Build WMI.Search.Build.TrialRate

variable {K E : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {b r n q γ γ' H ub bb p arc queue lo w y T gBox : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Stage c E E} {enc : K ≃ Fin q} {η time : ℝ}
variable {P : Engines enc η γ γ'} {hb : 2^H≤b}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)} {ρ : Equiv.Perm (Fin r)}
variable {Bk : Twin.Book K r n} {perm : Shift r n}
variable {left right : Cmd} {s t : State b} {f : V E r → Bool}
variable {middleFee : ℕ→ℕ}
noncomputable section

def assembled (P : Engines enc η γ γ') (w : ℕ) : Cmd :=
  .seq (prime P w) (panels q (enc 0).val)

omit [DecidableEq E] [DecidableEq K] in
theorem cap_width (bound : A.q.labels.length*r+2*r<2^b) {h : ℕ} (pos : 0<h) (le : h≤r) :
    ∀ i, normal r A.q.labels.length h i<2^b := by
  intro i
  have hr := pos.trans_le le
  have prod := Nat.le_mul_of_pos_right A.q.labels.length hr
  cases i
  · change h<2^b
    omega
  · exact lt_of_le_of_lt (normal_right_le hr le) (prod.trans_lt (by omega))

set_option maxHeartbeats 1800000 in
theorem archive_launch (S : Base P H hb perm A Bk π σ ρ s) (M : Resident A Bk f π σ s)
    (ar : Generic.QueueStart P (VBank.Z P r n H perm) s t)
    (hL : 2^H≤n+2) (first : p+3*r=arc)
    (span : Radix.baseBits (2*cols r n)*8≤b) (low : P.cell n+5+(n+r+r)≤p)
    (shape : BandTwin.Shape A n)
    (last : arc+5+stride r (Keys r n) b (Window b r n) gBox*(r+1)≤queue)
    (head : t.reg 165=word b (p+3*r)) (dest : t.reg 163=word b queue)
    (cur : A.q.Cursor lo) (bound : A.q.labels.length*r+2*r<2^b)
    (room : queue+Priority.Stage.eventMax r A.q.labels.length<2^b)
    (pad : Priority.Stage.eventMax r A.q.labels.length≤mass r (Keys r n))
    (bits : 1<b) (hr : 0<r) (width : 30<2^b)
    (seed : SeedRAM.Fit b (A.seedJob (SlotsInit.index false r n) (keybase r n) p lo))
    (tags : A.NormalTags) (clock : 2*A.q.top+1<2^b)
    (args : SeedRAM.Args t (A.seedJob (SlotsInit.index false r n) (keybase r n) p lo))
    (resident : Priority.Stage.Resident t A (SlotsInit.index false r n) (keybase r n) lo)
    (price : ∀ h, middleFee h≤phaseClock r n+headerCeiling T r n)
    (stroke :
      let keys := cutAt A Bk f M.stored.labels
      let twins := BandTwin.twin shape enc hb gBox (arc+5) keys (fun i => (Bk.cache i).history.length) time η
      let D := BandTwin.layout shape enc hb gBox (arc+5) keys (fun i => (Bk.cache i).history.length) time η
      let J := D.dynamic A lo p (arc+5) queue enc left right
        (fees (fun _ => cost P gBox r n b) (fun h => middleFee h+28))
      Fits D J (mass r (Keys r n)) →
      PanelPhase P A π ρ Bk (VBank.Z P r n H perm) D left right (panels q (enc 0).val) H ub bb
        (mass r (Keys r n)) p (arc+5) queue lo (fun _ => cost P gBox r n b) (fun h => middleFee h+28)
        (Loaded P H hb gBox perm A Bk π σ ρ J p arc lo keys twins)) :
    let D := BandTwin.layout shape enc hb gBox (arc+5) (cutAt A Bk f M.stored.labels)
      (fun i => (Bk.cache i).history.length) time η
    Stage.Launch A lo t (SlotsInit.index false r n) (keybase r n) p
      (D.dynamic A lo p (arc+5) queue enc left right (fun _ => canonicalPre P gBox r n b T))
      (prepare (assembled P gBox)) (Numeric.command false enc left) (Tall.probe enc right) := by
  intro D
  let keys := cutAt A Bk f M.stored.labels
  let twins := BandTwin.twin shape enc hb gBox (arc+5) keys (fun i => (Bk.cache i).history.length) time η
  let fee := fees (fun _ => cost P gBox r n b) (fun h => middleFee h+28)
  let J := D.dynamic A lo p (arc+5) queue enc left right fee
  have G : D=physical r (Keys r n) (Window b r n) gBox (arc+5) keys twins := rfl
  have F : Fits D J (mass r (Keys r n)) := by
    rw [G]
    exact DynamicLayout.fits keys twins bits (fun _ => rfl) last (by change queue < _;omega)
  have chamber := high_supplier (p:=p) (arc:=arc) (α:=lo) S M hL low span ar first
    (show keys=cutAt A Bk f M.stored.labels from rfl) G (show J=_ from rfl) F
  have joined := dynamic_chain chamber (stroke F)
  have go := joined.launch (J:=J) rfl F bound hr cur (by omega) pad room seed tags clock args resident width head dest
  apply Stage.Launch.reclock_dynamic D enc left right fee (fun _ => canonicalPre P gBox r n b T) go
  intro h _ _
  unfold fee fees canonicalPre
  dsimp only
  have C := price h
  omega


set_option maxHeartbeats 1800000 in
theorem archive_trial (S : Base P H hb perm A Bk π σ ρ s) (M : Resident A Bk f π σ s)
    (ar : Generic.QueueStart P (VBank.Z P r n H perm) s t)
    (hL : 2^H≤n+2) (start : p=ptr y n) (first : p+3*r=arc)
    (span : Radix.baseBits (2*cols r n)*8≤b) (low : P.cell n+5+(n+r+r)≤p)
    (last : arc+5+stride r (Keys r n) b (Window b r n) gBox*(r+1)≤queue)
    (head : t.reg 165=word b (p+3*r)) (dest : t.reg 163=word b queue)
    (cur : A.q.Cursor lo) (bound : A.q.labels.length*r+2*r<2^b)
    (room : queue+Priority.Stage.eventMax r A.q.labels.length<2^b)
    (pad : Priority.Stage.eventMax r A.q.labels.length≤mass r (Keys r n))
    (bits : 1<b) (hr : 0<r) (width : 30<2^b)
    (seed : SeedRAM.Fit b (A.seedJob (SlotsInit.index false r n) (keybase r n) p lo))
    (tags : A.NormalTags) (clock : 2*A.q.top+1<2^b)
    (args : SeedRAM.Args t (A.seedJob (SlotsInit.index false r n) (keybase r n) p lo))
    (resident : Priority.Stage.Resident t A (SlotsInit.index false r n) (keybase r n) lo)
    (price : ∀ h, middleFee h≤phaseClock r n+headerCeiling T r n)
    (stroke :
      let keys := cutAt A Bk f M.stored.labels
      let twins := BandTwin.twin S.shape enc hb gBox (arc+5) keys (fun i => (Bk.cache i).history.length) time η
      let D := BandTwin.layout S.shape enc hb gBox (arc+5) keys (fun i => (Bk.cache i).history.length) time η
      let J := D.dynamic A lo p (arc+5) queue enc left right
        (fees (fun _ => cost P gBox r n b) (fun h => middleFee h+28))
      Fits D J (mass r (Keys r n)) →
      PanelPhase P A π ρ Bk (VBank.Z P r n H perm) D left right (panels q (enc 0).val) H ub bb
        (mass r (Keys r n)) p (arc+5) queue lo (fun _ => cost P gBox r n b) (fun h => middleFee h+28)
        (Loaded P H hb gBox perm A Bk π σ ρ J p arc lo keys twins)) :
    Nonempty (CanonicalTrial P A t hb n lo y gBox T gBox (fun i => (Bk.cache i).history.length)
      (assembled P gBox) left right time) := by
  subst p
  refine S.canonical_trial M (base:=arc+5) (queue:=queue)
    (fun _ => canonicalPre P gBox r n b T) (fun _ _ _ => le_rfl) ?_
  exact archive_launch S M ar hL first span low S.shape last head dest cur bound room pad
    bits hr width seed tags clock args resident price stroke

end
end WMI.PivotCache.Rebase.Register.Preflight

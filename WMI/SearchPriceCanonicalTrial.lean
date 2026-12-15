import WMI.SearchPriceMeasuredPreflight
import WMI.SearchPriceAxisTrials

/-! An exact launch plus its canonical shape already determines the
per-cap body and pricing. The supplier has no free row-dependent tariff
or future accepted cap. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Search WMI.Search.Cut WMI.Search.Build.Rebase
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Contract WMI.Cost
open WMI.Packed WMI.PivotCache WMI.PivotCache.Bank WMI.PivotCache.Rebase.Register WMI.Cost.Trace
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual
noncomputable section
variable {F E : Type} [Field F] [DecidableEq F] [DecidableEq E]
variable {b r n N H q g j w T gBox cw Q lo y : ℕ}
variable {e : F ≃ Fin q} {η time : ℝ} {P : Engines e η g j}
variable {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {A : Stage c E E}
variable {s : State b} {hb : 2^H≤b} {hist : Bool→ℕ}
variable {preflight left right : Cmd}

structure CanonicalTrial (P : Engines e η g j) (A : Stage c E E) (s : State b) (hb : 2^H≤b)
    (n lo y w T gBox : ℕ) (hist : Bool→ℕ) (preflight left right : Cmd) (time : ℝ) where
  shape : BandTwin.Shape A n
  keys : ℕ→ℕ
  ordered : Monotone keys
  zero : keys 0=0
  large : 2*A.q.top+1<keys (2^Cuts.height r)
  base : ℕ
  queue : ℕ
  launch : let D := BandTwin.layout shape e hb gBox base keys hist time η
    Stage.Launch A lo s (SlotsInit.index false r n) (WMI.PivotCache.Rebase.keybase r n)
      (ptr y n) (D.dynamic A lo (ptr y n) base queue e left right (fun _=>canonicalPre P w r n b T))
      (prepare preflight) (Gather.Numeric.command false e left) (Gather.Tall.probe e right)

theorem CanonicalTrial.ordinary
    (C : CanonicalTrial P A s hb n lo y w T gBox hist preflight left right time)
    (labels : n≤A.q.labels.length) (placement : H=depth r n Q)
    (mode : Full.Mode n r Q) (hr : 0<r) (hn : r≤n) (bits : b≤wordBits cw n)
    (inner : ∀ i, hist i≤blockSize r) :
    let D := BandTwin.layout C.shape e hb gBox C.base C.keys hist time η
    ∀ h, 0<h → h≤r →
      Nonempty (MobileLedger A D e left right lo C.base h H time η) ∧
      (canonicalPre P w r n b T:ℝ)≤totalPreFactor cw T (ordinaryStartup P w cw Q)*L r^3*
        light r n (density n r Q η) := by
  intro D h h0 hr'
  refine ⟨MobileLedger.of_layout_ordinary C.shape hb C.keys C.ordered C.zero C.large labels labels
    placement hr hn mode h0 hr' inner,?_⟩
  exact canonicalPre_ordinary P w T hr hn bits mode density_nonneg

theorem CanonicalTrial.compact
    (C : CanonicalTrial P A s hb n lo y w T gBox hist preflight left right time)
    (placement : H=0)
    (labels : n≤A.q.labels.length) (hr : 0<r) (hn : r≤n) (ambient : n≤N)
    (keep : n≤r^2) (bits : b≤wordBits cw N) (inner : ∀ i, hist i≤blockSize r) :
    let D := BandTwin.layout C.shape e hb gBox C.base C.keys hist time η
    ∀ h, 0<h → h≤r →
      Nonempty (MobileLedger A D e left right lo C.base h H time η) ∧
      (canonicalPre P w r n b T:ℝ)≤totalPreFactor cw T (compactStartup P w cw)*(r:ℝ)^4*L N^3 := by
  subst H
  intro D h h0 hr'
  exact ⟨MobileLedger.of_layout_compact C.shape hb C.keys C.ordered C.zero C.large labels
    hr (hn.trans labels) h0 hr' inner,canonicalPre_compact P w T hr hn ambient keep bits⟩

end
end WMI.Search.Build.TrialRate

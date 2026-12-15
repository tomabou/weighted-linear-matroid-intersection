import WMI.SearchPriceCanonicalTrial
import WMI.SearchPriceCompactPaid

/-! The compact launch is priced from the exact canonical stage at the
original word width. No separately provided ledger at future caps. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Search WMI.Search.Cut WMI.Search.Build.Rebase
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Contract WMI.Cost
open WMI.Packed WMI.PivotCache WMI.PivotCache.Bank WMI.PivotCache.Rebase.Register WMI.Cost.Trace
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual
noncomputable section
variable {F E : Type} [Field F] [DecidableEq F] [DecidableEq E]
variable {b r n N q g j w T gBox cw y : ℕ}
variable {e : F ≃ Fin q} {η time : ℝ} {P : Engines e η g j}
variable {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {A : Stage c E E}
variable {s : State b} {hb : 2^0≤b} {hist : Bool→ℕ} {Z : TwinDual.Layout r n}
variable {preflight left right : Cmd}

def CanonicalCaps (P : Engines e η g j) (Z : TwinDual.Layout r n) (A : Stage c E E)
    (s : State b) (hb : 2^0≤b) (y w T gBox : ℕ) (hist : Bool→ℕ)
    (preflight left right : Cmd) (time : ℝ) :=
  ∀ t, ArchiveStart P Z s t →
    Nonempty (CanonicalTrial P A t hb n (s.reg 141).val y w T gBox hist preflight left right time)

theorem CanonicalCaps.measured
    (W : CanonicalCaps P Z A s hb y w T gBox hist preflight left right time)
    (labels : n≤A.q.labels.length) (hr : 0<r) (hn : r≤n) (ambient : n≤N)
    (keep : n≤r^2) (bits : b≤wordBits cw N) (inner : ∀ i, hist i≤blockSize r) :
    CompactMeasuredCaps (N:=N) P Z A s preflight left right y time
      (totalPreFactor cw T (compactStartup P w cw)) := by
  intro t archive
  obtain ⟨C⟩ := W t archive
  refine ⟨_,C.base,C.queue,fun _=>canonicalPre P w r n b T,C.launch,?_⟩
  exact C.compact rfl labels hr hn ambient keep bits inner

end
end WMI.Search.Build.TrialRate

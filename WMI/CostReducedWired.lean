import WMI.CostReducedCanonical
import WMI.GXCompactTrial
import WMI.SearchClinicKitFamily

/-! Compact width is inherited from the original input. Choose both
word and time constants before seeing any dimensions or weights. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.Cost.Wide WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.Search.Build WMI.Search.Build.TrialRate WMI.Search.Build.Rebase
noncomputable section
variable {F : Type} [Field F] {Q : ℕ} {η : ℝ}
local instance decEqConcrete : DecidableEq F := Classical.decEq F
variable {e : F ≃ Fin Q} {g h : ℕ}

theorem compact_local_width {r n k c cw : ℕ} (rank : r≤k) (card : k≤n)
    (W : minimumFactor cw 2≤c) :
    wordBits cw (Seed.cols r k+wordBits c n)≤wordBits c n := by
  have m : Seed.cols r k≤(n+2)^2 := by
    unfold Seed.cols
    rw [pow_two]
    nlinarith
  exact (self_width_atLeast cw 2 c W n _ m).1

theorem compact_wired (B : Twin.Engines e η g h) (d : ℕ)
    {mul : Cmd} {box power exp cw yBound minBox : ℕ} {extra : ℕ→Cmd→ℕ} {time : ℝ}
    (g₀ : 9≤g) (hη : 0<η) (half : η≤1/2)
    (kit : Band.Clinic.UniformKit e η yBound minBox extra mul box power exp cw time)
    (le : B.tier 3≤yBound) :
    Axis.CompactFamily e d η := by
  let minSpare := max (minimumFactor cw 2) 1
  have all : CompactProviders B d := by
    refine ⟨0,?_⟩
    intro qB _
    refine ⟨3,3,minSpare,Preflight.assembled B box,mul,mul,by omega,?_⟩
    intro spare text S
    let c := compactWidth (Q:=Q) text d qB spare
    let w := Unified.workExp d qB spare
    have w0 : d+6+spare≤w := le_max_left _ _
    have c0 : w≤c := by unfold c compactWidth factor w;omega
    have minOK : minimumFactor cw 2≤c := (le_max_left _ _).trans
      (S.trans ((Nat.le_add_left _ _).trans (w0.trans c0)))
    have pos : 1≤spare := (le_max_right _ _).trans S
    let preFactor := totalPreFactor c 640 (compactStartup B box c)
    have PF : 0≤preFactor := by
      unfold preFactor totalPreFactor compactStartup
      unfold preflightFactor headerFactor
      positivity
    refine ⟨time,preFactor,kit.time_pos.le,PF,canonical_provider (gBox:=box) B ?_⟩
    intro r n a ha rank wide b hb keep lab i m u s book perm f hk budget cut U guard t archive
    have Ambient : keep.card≤n := by simpa using (Finset.card_le_univ keep)
    have localWidth := compact_local_width U.live.axes.room.old.rank Ambient minOK
    have R : Rebase.Range r n d (wordBits c n) := Rebase.Range.original text e ha (by omega : d+7≤w)
    exact Preflight.compact_trial U guard ha budget R cut (by omega : 3≤3) le localWidth kit t archive
  exact compact_axis B d g₀ hη.le (half.trans (by norm_num)) all

end
end WMI.Cost.WideOuter.Reduced.Lifecycle


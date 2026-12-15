import WMI.CostUnifiedPolyRank
import WMI.CostProfileGroupAt

/-! Fixing the executable front end. This is not the main theorem:
the only supplied hypotheses are local higher-rank weighted solvers
at the widths and parameters chosen for the real guarded bytecode. -/
namespace WMI.Cost.UnifiedPoly
open WMI.RAM WMI.Contract WMI.Cold
open WMI.Cost.Unified (workExp)
open WMI.Cost.UnifiedEnough (code)
open WMI.Cost.Trace WMI.Cost.Aspect
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] {Q : ℕ}

def finalCode (e : F ≃ Fin Q) (d q : ℕ) (solve profile scale : Cmd) : Program :=
  compile (RankGate.code (RankOne.scan (e 0).val) (code d q solve profile scale))

def HigherKernels (e : F ≃ Fin Q) (d p q M spare jC pC MC : ℕ) (η : ℝ)
    (solve profile scale : Cmd) : Prop :=
  ∀ (r n : ℕ) (a : Problem F r n) (ha : a.admissible d), 2≤r →
    let b := wordBits (factor (finalCode e d q solve profile scale) Q d (workExp d q spare)) n
    (Full.Mode n r q →
      Nonempty (Outer.Kernel e ha b solve η (Full.lanes n r q) ((M:ℝ)*L r^p))) ∧
    (WideFull.Mode n r q →
      Nonempty (WideOuter.Enough.Kernel e ha b scale η (compactTariff MC jC pC n r)))

theorem native_front (e : F ≃ Fin Q) (d : ℕ) {ε η : ℝ} (hη : 0<η)
    (hhalf : η≤1/2) (hε : 2*η<ε) :
    ∃ (profile : Cmd) (minBranch minSpare : ℕ), ∀ (q spare p M jC pC MC : ℕ) (solve scale : Cmd),
      minBranch≤q → minSpare≤spare → jC≤q →
      HigherKernels e d p q M spare jC pC MC η solve profile scale →
      EpsilonUniform e d ε := by
  obtain ⟨profile,minExp,minBranch,realProfile⟩ := ProfileDriver.Groups.producer_at e d hη
  refine ⟨profile,minBranch,minExp,?_⟩
  intro q spare p M jC pC MC solve scale hq hs hc hK
  let P := finalCode e d q solve profile scale
  have hWork : minExp≤workExp d q spare := by
    unfold workExp
    exact (hs.trans (Nat.le_add_left _ _)).trans (Nat.le_max_left _ _)
  obtain ⟨B,produces⟩ := realProfile P q (workExp d q spare) hWork hq
  refine rank_aspect_wordRAM e hη.le hhalf hε d p q M B spare jC pC MC solve profile scale hc ?_
  intro r n a ha hr
  obtain ⟨h₁,h₂⟩ := hK r n a ha hr
  exact ⟨h₁,fun mode => ⟨produces a p ha mode,h₂ mode⟩⟩

end
end WMI.Cost.UnifiedPoly


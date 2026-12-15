import WMI.CostUnifiedPoly
import WMI.RankOneAt

/-! The real rank-one cold path with the same final width as the
two higher-rank aspect cases. The higher-rank hypotheses remain
uninstantiated here. -/
namespace WMI.Cost.UnifiedPoly
open WMI.RAM WMI.Contract WMI.Cold
open WMI.Cost.Unified (workExp)
open WMI.Cost.UnifiedEnough (code)

noncomputable section
variable {F : Type} [Field F] {Q d q spare : ℕ} {ε η : ℝ}

theorem tiny_clause (e : F ≃ Fin Q) (P : Program) :
    RankGate.Clause e d ε (factor P Q d (workExp d q spare)) 40
      (fun r => r=1) (RankOne.scan (e 0).val) := by
  intro r n a ha hr
  subst r
  intro b
  obtain ⟨_,_,hSpace,_,field⟩ := Cold.uniform e a P d (workExp d q spare) ha.2.1 ha.2.2.1
  have hE : d+4 ≤ workExp d q spare := by
    unfold workExp
    exact (show d+4≤d+6+spare by omega).trans (Nat.le_max_left _ _)
  have pow : (n+2)^(d+4)<2^b :=
    ((Nat.pow_le_pow_right (by omega) hE).trans (Nat.le_add_left _ _)).trans_lt hSpace
  obtain ⟨t,k,p,hExec,hOutput,hCorrect,hK⟩ := RankOne.AtWidth.exec_at e a d ha.2.2.1 field.le pow
  refine ⟨t,k,p,hExec,hOutput,hCorrect,?_⟩
  have hK' : (k:ℝ) ≤ 32*(n:ℝ)+8 := by exact_mod_cast hK
  have hN : (1:ℝ)≤n := by exact_mod_cast ha.2.1
  simp
  linarith

theorem raise_clause {e : F ≃ Fin Q} {cw C D : ℕ} {pred : ℕ → Prop}
    {cmd : Cmd} (h : RankGate.Clause e d ε cw C pred cmd) (hle : C≤D) :
    RankGate.Clause e d ε cw D pred cmd := by
  intro r n a ha hP b
  obtain ⟨t,k,p,h₁,h₂,h₃,h₄⟩ := h a ha hP
  refine ⟨t,k,p,h₁,h₂,h₃,h₄.trans ?_⟩
  gcongr

theorem rank_aspect_wordRAM (e : F ≃ Fin Q) (hη : 0≤η) (hη' : η ≤ 1/2)
    (hε : 2*η<ε) (d p q M B spare jC pC MC : ℕ) (solve profile scale : Cmd)
    (hc : jC≤q)
    (h : AtConditions e d p q M B spare jC pC MC η solve profile scale
      (compile (RankGate.code (RankOne.scan (e 0).val) (code d q solve profile scale)))) :
    EpsilonUniform e d ε := by
  let tiny := RankOne.scan (e 0).val
  let higher := code d q solve profile scale
  let P := compile (RankGate.code tiny higher)
  obtain ⟨C,higherProof⟩ := higher_clause e hη hη' hε d p q M B spare jC pC MC solve profile scale P hc h
  have hpos : 0<ε := by linarith
  have small : RankGate.Clause e d ε (factor P Q d (workExp d q spare)) 40
      (fun r => r=1) tiny := tiny_clause (d:=d) (q:=q) (spare:=spare) (ε:=ε) e P
  exact RankGate.uniform e d (workExp d q spare) hpos tiny higher (40+C)
    (raise_clause small (Nat.le_add_right _ _))
    (raise_clause higherProof (Nat.le_add_left _ _))

end
end WMI.Cost.UnifiedPoly


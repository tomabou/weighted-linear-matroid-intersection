import WMI.PivotAxisMobile
import WMI.CostRankPolyFrame

/-! # Selecting one ordinary and one retained kernel for the guarded solver

The order of choices is part of the proof. We choose a branch exponent,
then both commands and then a *single* spare width, all independently
of input dimensions. The final text may enter the word-width estimate
but never the construction of a command after its own definition.
The local producers remain hypotheses here. -/
namespace WMI.PivotCache.Rebase.Register.Axis
open WMI.RAM WMI.Contract WMI.Cost
open WMI.PivotCache.Twin (Engines)
open WMI.Cost.Unified (workExp)
open WMI.Cost.UnifiedPoly (compactTariff finalCode)
variable {F : Type} [Field F] [DecidableEq F] {q g h d : ℕ} {η ε : ℝ}
  {e : F ≃ Fin q} {P : Engines e η g h}
noncomputable section

def NativeFamily (P : Engines e η g h) (d : ℕ) : Prop :=
  ∃ minQ, ∀ (Q : ℕ), minQ≤Q →
    ∃ (y j minSpare : ℕ) (pre left right : Cmd), P.reserve+3≤y ∧
    ∀ (spare : ℕ) (text : Program), minSpare≤spare →
      ∃ time preFactor, 0≤time ∧ 0≤preFactor ∧
        Deploy P d Q y j (WMI.Cold.factor text q d (workExp d Q spare))
          pre left right time preFactor

def CompactFamily (e : F ≃ Fin q) (d : ℕ) (η : ℝ) : Prop :=
  ∃ (jC minQ : ℕ), ∀ (Q : ℕ), minQ≤Q →
    ∃ (scale : Cmd) (minSpare : ℕ), ∀ (spare : ℕ) (text : Program), minSpare≤spare →
      ∃ (pC MC : ℕ), ∀ {r n} {a : Problem F r n} (ha : a.admissible d), 2≤r →
        WideFull.Mode n r Q →
        Nonempty (WideOuter.Enough.Kernel e ha
          (wordBits (WMI.Cold.factor text q d (workExp d Q spare)) n)
          scale η (compactTariff MC jC pC n r))

theorem combineFamilies (P : Engines e η g h) (hg : 9≤g) (hη : 0<η)
    (half : η≤1/2) (eps : 2*η<ε)
    (N : NativeFamily P d) (C : CompactFamily e d η) :
    EpsilonUniform e d ε := by
  obtain ⟨profile,q₀,w₀,front⟩ := UnifiedPoly.native_front e d hη half eps
  obtain ⟨q₁,native⟩ := N
  obtain ⟨jC,q₂,compact⟩ := C
  let Q := max (max q₀ q₁) (max q₂ jC)
  obtain ⟨y,j,w₁,pre,left,right,hy,stages⟩ := native Q (by unfold Q;omega)
  obtain ⟨scale,w₂,wide⟩ := compact Q (by unfold Q;omega)
  let spare := max (max w₀ w₁) (max w₂ (ordinarySpare P Q y j pre left right))
  let solve := ordinaryCode P Q y j pre left right
  let text := finalCode e d Q solve profile scale
  let cw := WMI.Cold.factor text q d (workExp d Q spare)
  obtain ⟨time,preFactor,ht,hp,Y⟩ := stages spare text (by unfold spare;omega)
  obtain ⟨pC,MC,W⟩ := wide spare text (by unfold spare;omega)
  obtain ⟨M,hM⟩ := exists_nat_gt (ordinaryTime P d Q y j cw time preFactor)
  refine front Q spare 4 M jC pC MC solve scale (by unfold Q;omega)
    (by unfold spare;omega) (by unfold Q;omega) ?_
  intro r n a ha hr b
  constructor
  · intro mode
    exact ordinary P hg hη.le hy ht hp
      (show ordinarySpare P Q y j pre left right≤spare from le_max_of_le_right (le_max_right _ _))
      text (by decide : 4≤4) hM.le Y ha hr mode
  · exact W ha hr

theorem assembled (e : F ≃ Fin q) (d : ℕ) (ε : ℝ) (hε : 0<ε)
    (families : ∀ (η : ℝ), 0<η → η≤1/2 →
      ∃ (g h : ℕ) (P : Engines e η g h), 9≤g ∧ NativeFamily P d ∧ CompactFamily e d η) :
    EpsilonUniform e d ε := by
  let η := min (ε/4) (1/4)
  have hp : 0<η := by unfold η;positivity
  have hu : η ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have hl : η ≤ ε/4 := min_le_left _ _
  obtain ⟨_,_,P,hg,N,C⟩ := families η hp hu
  exact combineFamilies P hg hp hu (by linarith) N C

end
end WMI.PivotCache.Rebase.Register.Axis

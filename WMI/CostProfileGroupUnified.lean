import WMI.CostProfileGroupSupply
import WMI.CostUnified

/-! The real very-wide producer at the final guarded program's width.
The only remaining wide-side obligation is the reduced weighted scale
solver, not sorting, profile construction or tensor elimination. -/
namespace WMI.Cost.ProfileDriver.Groups
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cold WMI.Cost.Aspect
variable {F : Type} [Field F] [DecidableEq F] {q : ℕ}

theorem unified_producer (e : F ≃ Fin q) (d : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ (profile : Cmd) (minExp minBranch : ℕ),
      ∀ (solve scale : Cmd) (branchQ spare : ℕ),
        minExp≤WMI.Cost.Unified.workExp d branchQ spare →
        minBranch≤branchQ →
        ∃ B : ℕ, ∀ {r N} (a : Problem F r N) (p : ℕ),
          a.admissible d → WMI.Cost.WideFull.Mode N r branchQ →
          WMI.Cost.WideOuter.Producer e a d
            (wordBits (WMI.Cost.Unified.wordFactor q d branchQ spare solve profile scale) N) profile
            ((B:ℝ)*WMI.Cost.L r^(p+1)*branch N r (p+1) (branchQ+4) η) := by
  obtain ⟨C,hC,wideFamily⟩ := wide_family e hη
  obtain ⟨mul,cw,space,time,_,ht,_,run⟩ := family_code e (addrExponent q C) (wideFamily _)
  let core := positiveCode e C mul
  let profile := producerCmd e d (emptyOrCore core)
  let workDeg := roomExponent q C space
  let minExp := max cw (max (WMI.Cost.Radix.sortExponent d) (q+6+max workDeg 5))
  let ν := nodeExponent C η
  let minBranch := ⌈2*ν⌉₊
  refine ⟨profile,minExp,minBranch,?_⟩
  intro solve scale branchQ spare expFit qFit
  let E := WMI.Cost.Unified.workExp d branchQ spare
  let P := compile (WMI.Cost.Unified.code d branchQ solve profile scale)
  let c := Cold.factor P q d E
  let A := nodeA q c time
  let B := nodeB q C time
  let M := ⌈feeConstant (A+7*q) (B+29) η ν⌉₊
  refine ⟨M+nonResidualConstant e c+150*d+212,?_⟩
  intro r N a p ha wide
  let b := wordBits c N
  let work := (N+2)^workDeg
  let fee := residualNodeFee b q (Rows.parts N r.sqrt) C time η
  have hBq : (minBranch:ℝ)≤branchQ := by exact_mod_cast qFit
  have qOK : 2*ν≤(branchQ:ℝ)+4 := ((Nat.le_ceil _).trans hBq).trans (by linarith)
  have cwFit : cw≤E := (le_max_left _ _).trans expFit
  have radixFit : WMI.Cost.Radix.sortExponent d≤E :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans expFit
  have roomFit : q+6+max workDeg 5≤E := ((le_max_right _ _).trans (le_max_right _ _)).trans expFit
  have Y : WideProduct e C cw space time η mul := @run
  have native : NonemptySupply e b r N core fee work :=
    supply e P mul time η Y ha wide cwFit roomFit rfl
  have nu : 1<ν := by
    unfold ν nodeExponent
    have := Nat.cast_nonneg (α:=ℝ) C
    linarith
  have hA : 0≤A := by unfold A nodeA;positivity
  have hB : 0≤B := by unfold B nodeB;positivity
  have paid (j : ℕ) : (fee j:ℝ) ≤
      A*(Rows.parts N r.sqrt:ℝ)*(2:ℝ)^((1+η)*(j:ℝ))+B*(2:ℝ)^(ν*(j:ℝ)) :=
    tariff_node_log hC ht.le hη.le ha.1 ha.2.1 le_rfl
  intro s hS
  exact positive_producer e P E workDeg M p branchQ core fee work A B η ν ha native le_rfl roomFit
    radixFit rfl wide hA hB hη nu qOK (Nat.le_ceil _) paid hS

#print axioms actual_wide_producer
#print axioms unified_producer
end WMI.Cost.ProfileDriver.Groups


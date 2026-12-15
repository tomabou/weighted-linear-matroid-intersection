import WMI.PivotAxisFamily
import WMI.CostReducedWired

/-!
# Uniform bounded-word exact weighted linear matroid intersection

A fixed finite-field encoding, polynomial weight exponent and positive
slack determine one finite instruction stream. The witness covers all
admissible ranks and ground sizes and returns either an exact
maximum-weight common basis on the original labels or infeasibility.
-/
namespace WMI

open WMI.Contract WMI.PivotCache WMI.PivotCache.Rebase.Register
open WMI.Search.Build.Band WMI.Cost.WideOuter.Reduced.Lifecycle

set_option maxHeartbeats 2000000 in
theorem deterministic_word_ram {F : Type} [Field F] {q : ℕ}
    (enc : F ≃ Fin q) (d : ℕ) (ε : ℝ) (positive : 0<ε) :
    EpsilonUniform enc d ε := by
  classical
  apply Axis.assembled enc d ε positive
  intro η η₀ ηhalf
  obtain ⟨h,⟨P⟩⟩ := Twin.engines enc 9 (by decide) η₀
  obtain ⟨mul,g,e,exp,cw,time,kit⟩ := Clinic.uniform_kit enc η₀ (P.tier 3) 9 (fun _ _ => 0)
  exact ⟨9,h,P,by decide,Axis.native_family P (by decide) η₀ d,
    compact_wired P d (by decide) η₀ ηhalf kit le_rfl⟩

#print axioms deterministic_word_ram

end WMI

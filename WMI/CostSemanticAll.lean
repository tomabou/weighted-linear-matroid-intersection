import WMI.CostGreedySemantic
import WMI.CostActiveLedger
import WMI.GXBilled

/-!
# All aspect ratios have inhabited semantic cost certificates

The dense and middle cases use the paid chronological semantic GX run.
The very-wide case first selects the greedy rank-one profile and uses
the reduced semantic run. This certifies an event-rate ledger, not
instruction counts or the existence of a fast RAM kernel.
-/
namespace WMI.Cost.Summary
open WMI.Contract WMI.GX.Solver WMI.Cost.Trace
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] {r n d q : ℕ} {a : Problem F r n}
variable {ha : a.admissible d}

/-- The full-width certificates carry the exact chronological search
log, billed by the proved live replay. The filtered certificate's
enumeration is the chosen descending sort. -/
inductive Source (cut : ℕ) : Record ha q → Prop where
  | scalar {h c logs} : Billed a d cut c logs → Source cut (.scalar h c)
  | packed {h h' c logs} : Billed a d cut c logs → Source cut (.packed h h' c)
  | wide {h h' c} :
      Source cut (.wide h h' (Wide.Semantic.sorted a) (Wide.Semantic.sorted_order a)
        (Wide.Semantic.sorted_mem a) c)

theorem realized (ha : a.admissible d) (q cut : ℕ) :
    ∃ R : Record ha q, Source cut R := by
  by_cases small : n ≤ r^(3*(q+4))
  · obtain ⟨logs,c,paid,_,_,_,_,_⟩ := charge ha cut
    exact ⟨.scalar small c,.scalar paid⟩
  have long := lt_of_not_ge small
  by_cases mid : n.log2*n.log2 < r
  · obtain ⟨logs,c,paid,_,_,_,_,_⟩ := charge ha cut
    exact ⟨.packed long mid c,.packed paid⟩
  · obtain ⟨c,_,_⟩ := Wide.Semantic.greedy ha cut 0 (by norm_num)
    exact ⟨.wide long (le_of_not_gt mid) _ _ _ c,.wide⟩

/-- This uniform semantic exponent is attained by an inhabited witness
in every mode. It is not Contract.EpsilonUniform: the charge is not
the actual instruction clock. -/
theorem semantic_uniform {ε : ℝ} (hε : 0 < ε) (d p q cut : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ r n : ℕ, ∀ a : Problem F r n, ∀ ha : a.admissible d,
      ∃ R : Record ha q, Source cut R ∧ a.correct R.output ∧
        R.charge p (min (ε/4) (1/2)) ≤ (C:ℝ) * n * (r:ℝ)^(3/2+ε) := by
  let η := min (ε/4) (1/2)
  have hη : 0 ≤ η := le_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hη'' : 2*η < ε := by
    have h := min_le_left (ε/4) (1/2)
    change η ≤ ε/4 at h
    linarith
  obtain ⟨C,hC,h⟩ := normalized (F:=F) hη hη' hη'' d p q
  refine ⟨C,hC,fun r n a ha => ?_⟩
  obtain ⟨R,src⟩ := realized ha q cut
  exact ⟨R,src,h r n a ha R⟩

end
end WMI.Cost.Summary


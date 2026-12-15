import WMI.CostReceipts
import WMI.CostWideSemantic
import WMI.SearchDebit

/-!
# The semantic Step ledger, with the live cursor debit discharged

The potential is the actual set of still eligible tags; the two
identity inventories are not axioms or user parameters. This accounting
is for the effective live scheduler, not the raw unfiltered search and
not yet a bounded-word execution.
-/

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Cost
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]

def Debit.canonical (hr : 0 < r) : Debit c F₀ F₁ where
  potential a lo side := a.potential lo side
  upper a lo side := a.potential_bound lo side
  finish a _ h side := a.live_spend hr h side
  commit a b cap es step i hi := by
    obtain ⟨j,_,_,hj,hd⟩ := step.debit hr hi
    exact ⟨j,hj,hd⟩

variable [Fintype E]
variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)}

theorem Journey.steps (h : a.Journey tape out) (hr : 0 < r) (hn : r ≤ n)
    (hlen : a.q.labels.length ≤ n) (hinit : a.state.deficit = r) :
    ∃ k, ∃ (u : Blocks a tape out k),
      let S := u.steps (Debit.canonical hr) hr hn hlen hinit
      S.size^2 ≤ 20*r+1 ∧ S.scale.epochCount ≤ 3*r ∧
        S.perfect.b = (out.q.hp.finish u.finish).b := by
  obtain ⟨k,⟨u⟩⟩ := h.split
  let S := u.steps (Debit.canonical hr) hr hn hlen hinit
  exact ⟨k,u,S.bounds.1,S.bounds.2,u.perfect_same _ hr hn hlen hinit⟩

end
end WMI.GX.Net.Priority.Stage

namespace WMI.Cost.Wide.Semantic
open WMI.Contract WMI.Cost.Trace WMI.GX.Net.Priority.Stage
open WMI.TensorPrune
noncomputable section
variable {F : Type} [Field F] [DecidableEq F] {r n d : ℕ} {a : Problem F r n}
variable {keep : Finset (Fin n)}

theorem debit (hr : 0 < r) : NeedDebit a keep d := fun _ => ⟨Debit.canonical hr⟩

/-- A completed normalized reduced trace exists, without an extra
assumption on which searches succeed or which basis is produced. Its
physical and sorting implementations remain separate obligations. -/
theorem solve (ha : a.admissible d) (profile : ReplacementProfile a.left a.right a.weight keep)
    (hk : keep.card ≤ r^2) (cut : ℕ) (η : ℝ) (hη : η ≤ 1/2) :
    ∃ c : Chain a keep d (lengthBits r n d) (seed keep ha),
      a.correct c.answer ∧ c.bill η ≤ 1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4 :=
  normalized (debit ha.1) ha profile hk cut η hη

end
end WMI.Cost.Wide.Semantic


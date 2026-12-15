import WMI.CostLiveLedger
import WMI.CostSummary

/-!
# The reduced semantic run for the greedy profile is inhabited

This concretely chooses an ordering of the original labels and the
greedy retained set, not a guessed set with the desired rank. Selection
and sorting in this statement are mathematical functions, not a
verified fast RAM implementation.
-/
namespace WMI.Cost.Wide.Semantic
open WMI.Contract WMI.Cost.Trace WMI.TensorPrune
noncomputable section

variable {F : Type} [Field F] [DecidableEq F] {r n d : ℕ} {a : Problem F r n}

def sorted (a : Problem F r n) : List (Fin n) :=
  (List.finRange n).mergeSort (fun i j => decide (a.weight j ≤ a.weight i))

omit [Field F] [DecidableEq F] in
theorem sorted_order (a : Problem F r n) : (sorted a).Pairwise (fun i j => a.weight j ≤ a.weight i) := by
  have h := List.pairwise_mergeSort (le := fun (i j : Fin n) => decide (a.weight j ≤ a.weight i))
    (fun _ _ _ h₁ h₂ => decide_eq_true ((of_decide_eq_true h₂).trans (of_decide_eq_true h₁)))
    (fun i j => by rcases le_total (a.weight j) (a.weight i) with h|h <;> simp [h])
    (List.finRange n)
  exact h.imp (fun h => of_decide_eq_true h)

omit [Field F] [DecidableEq F] in
theorem sorted_mem (a : Problem F r n) (j : Fin n) : j ∈ sorted a := by simp [sorted]

theorem greedy (ha : a.admissible d) (cut : ℕ) (η : ℝ) (hη : η ≤ 1/2) :
    ∃ c : Summary.Reduced ha (sorted a),
      a.correct c.answer ∧ c.bill η ≤ 1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4 := by
  exact solve ha (select_profile _ _ _ _ (sorted_order a) (sorted_mem a))
    (select_card _ _) cut η hη

theorem record (ha : a.admissible d) (q cut : ℕ)
    (long : r^(3*(q+4)) < n) (large : r ≤ n.log2*n.log2) :
    Nonempty (Summary.Record ha q) := by
  obtain ⟨c,_,_⟩ := greedy ha cut 0 (by norm_num)
  exact ⟨.wide long large (sorted a) (sorted_order a) (sorted_mem a) c⟩

end
end WMI.Cost.Wide.Semantic


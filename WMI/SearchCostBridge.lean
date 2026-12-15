import WMI.SearchHistory
import WMI.CostSearch

/-!
# Actual packed query scripts in the amortised cost interface

A Step needs inventory and carry-over facts, not a guessed cap, successful
trial index or bound on the lengths of its DFS traces. A recursion level
uses distinct row/column slots across its disjoint topology intervals; its
per-node cap follows from the charged CPS evaluator.
-/
namespace WMI.Cost

open WMI.Search Finset

noncomputable section

variable {r n k z h : ℕ} {i : Bool}

def ofHistory (S : History.Step i z) (j : ℕ) : Entry :=
  ⟨S.graph j, S.roots j, S.hs j, S.ls j⟩

theorem sum_visits (S : History.Step i z) :
    (∑ j ∈ range z, quantity i (ofHistory S j).tape) ≤ S.hiPool.length + S.loPool.length := by
  have H (m : ℕ) : (∑ j ∈ range m, quantity i (ofHistory S j).tape) = S.used m := by
    induction m with
    | zero => simp [History.Step.used]
    | succ m ih =>
      rw [sum_range_succ, ih, History.Step.used]
      rfl
  rw [H]
  exact S.used_le

/-- Each epoch except possibly the last must have committed a success.
The two inventories are for the same chronological Step, not independent
searches with compatible aggregate counts. -/
def hasSuccess (e : Entry) : Bool := (answer e.tape).any (fun a => cost a == .win)

def successCount (S : History.Step i z) : ℕ :=
  ∑ j ∈ range z, if hasSuccess (ofHistory S j) then 1 else 0

def Replay.fromHistory (S : History.Step false z) (T : History.Step true z)
    (same : ∀ j < z, ofHistory S j = ofHistory T j)
    (slots₀ : S.hiPool.length + S.loPool.length ≤ r)
    (slots₁ : T.hiPool.length + T.loPool.length ≤ n)
    (success : ∀ j, j+1 < z → hasSuccess (ofHistory S j) = true)
    (complete : successCount S = k) : Replay r n k where
  count := z
  entry := ofHistory S
  exhaustion := by
    have hb : z - 1 ≤ successCount S := by
      unfold successCount
      have h : (∑ j ∈ range (z - 1),
          if hasSuccess (ofHistory S j) then 1 else 0 : ℕ) = z - 1 := by
        calc
          _ = ∑ _j ∈ range (z-1), (1 : ℕ) := by
            apply sum_congr rfl
            intro j hj
            have hm := mem_range.mp hj
            simp [success j (by omega)]
          _ = z-1 := by simp
      exact h.ge.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun _ _ _ => Nat.zero_le _))
    omega
  left := (sum_visits S).trans slots₀
  right := by
    have he : (∑ j ∈ range z, quantity true (ofHistory S j).tape) =
        ∑ j ∈ range z, quantity true (ofHistory T j).tape := by
      apply sum_congr rfl
      intro j hj
      rw [same _ (mem_range.mp hj)]
    rw [he]
    exact (sum_visits T).trans slots₁

def rowsOf (i : Bool) (e : Entry) (c : Budget) : List Packet :=
  (highStream e.graph e.seeds e.high c).filter (rowSide i)

def columnsOf (i : Bool) (e : Entry) : Seen :=
  e.graph.columns.filter (fun v => match v with
    | .target j _ => j == i
    | .source _ _ => false)

theorem rowsOf_le (i : Bool) (e : Entry) (c : Budget) :
    (rowsOf i e c).length ≤ c i := by
  rw [rowsOf, ← List.countP_eq_length_filter]
  exact query_budget _ _ _ _ _

/-- Physical slots at a level. Distinctness is on slot identity, not on
the size of the range or on the number of nonzero coefficients. -/
structure DistinctSlots {α : Type} (m width : ℕ) (slots : ℕ → List α) where
  available : List α
  bound : available.length ≤ width
  distinct : ((List.range m).flatMap slots).Nodup
  cover : ((List.range m).flatMap slots) ⊆ available

theorem DistinctSlots.sum_bound {α : Type} {m width : ℕ} {slots : ℕ → List α}
    (S : DistinctSlots m width slots) :
    (∑ j ∈ range m, (slots j).length) ≤ width := by
  have H (k : ℕ) : (∑ j ∈ range k, (slots j).length) = ((List.range k).flatMap slots).length := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, List.range_succ, List.flatMap_append]
      simp
  rw [H]
  exact (S.distinct.length_le_of_subset S.cover).trans S.bound

def Level.fromScripts (r n h : ℕ) (i : Bool) (m : ℕ) (e : ℕ → Entry)
    (rowSlots : DistinctSlots m (if i then n else r)
      (fun j => rowsOf i (e j) (normal r n h)))
    (colSlots : DistinctSlots m (if i then r else n)
      (fun j => columnsOf i (e j))) : Level r n h i where
  nodes := m
  rows := fun j => (rowsOf i (e j) (normal r n h)).length
  cols := fun j => (columnsOf i (e j)).length
  rowSum := rowSlots.sum_bound
  colSum := colSlots.sum_bound
  cap := fun j _ => rowsOf_le i (e j) _

end
end WMI.Cost


import WMI.SearchPriceRows
import WMI.SearchPriceSpans
import WMI.SearchTreeSupply

/-! The inventory bounds for the two concrete live source banks, rather
than an array of arbitrary query row IDs. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Nested.Dispatch WMI.Search.Recursive
open WMI.GX WMI.GX.Net Finset
variable {r n : ℕ} {E K F₀ F₁ : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

theorem source_supply (i : Bool) (actual : A.q.labels.length≤n) :
    ((supply A).filter (sourceSide i)).length ≤ if i then n else r := by
  have Z : A.q.graph.cols.filter (sourceSide i)=[] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    obtain ⟨_,_,rfl⟩ := target_only hv
    simp [sourceSide]
  unfold supply
  rw [List.filter_append,List.filter_append,Z]
  cases i
  · simp [List.filter_map,Function.comp_def,sourceSide]
  · simp [List.filter_map,Function.comp_def,sourceSide]
    exact (List.length_filter_le _ _).trans actual

theorem band_supply (i : Bool) (actual : A.q.labels.length≤n) (rank : Node → ℕ) (lo hi : ℕ) :
    (band (supply A) i rank lo hi).length ≤ if i then n else r := by
  refine (filter_length_mono (supply A) (p:=fun v => sourceSide i v && decide (lo≤rank v ∧ rank v<hi))
    (q:=sourceSide i) ?_).trans (source_supply i actual)
  intro a h
  exact ((Bool.and_eq_true _ _).mp h).1

theorem coord_sum {α : Type} (xs : List α) (f : α → ℕ) :
    (∑ i∈range xs.length, coord xs f i) = (xs.map f).sum := by
  rw [← Fin.sum_univ_getElem]
  simp only [List.getElem_map]
  rw [Finset.sum_fin_eq_sum_range]
  apply sum_congr (by simp)
  intro i hi
  have A := Finset.mem_range.mp hi
  rw [coord_get xs f (by simpa only [List.length_map] using A), dite_eq_left A]

end WMI.Search.Build

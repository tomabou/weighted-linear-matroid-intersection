import WMI.SearchPriceLevels
import WMI.SearchTreeQuota
import WMI.PackedTileCapArea

/-! Physical crossing inventory for the true clipped dispatcher. -/
namespace WMI.Search.Nested.Dispatch
open WMI.Search.Cut WMI.Search.Dual WMI.Search
open WMI.Search.Build
open WMI.Packed.Tile WMI.Packed Finset
noncomputable section
variable {b r n N h L k : ℕ} {side : Bool} {η : ℝ} {α : Type}

theorem callsAt_row_cap (caps : Budget) (T : Plan α) (f : Frozen) (xs : List Token)
    (d : ℕ) (x : Call α) (hx : x ∈ callsAt caps T f xs d) (i : Bool) :
    (Dual.inputs i x.stream).length ≤ caps i := by
  induction T generalizing f xs d with
  | leaf => simp [callsAt] at hx
  | node k _ hi _ B _ _ lo _ ih il =>
    cases d with
    | zero =>
      simp only [callsAt,List.mem_singleton] at hx
      subst x
      exact Quota.quota _ _ _ i
    | succ d =>
      simp only [callsAt,List.mem_append] at hx
      exact hx.elim (fun hx => ih _ _ _ hx) (fun hx => il _ _ _ hx)

def Call.rows (side : Bool) (x : Call (Twin b)) := (Dual.inputs side x.stream).length
def coord (xs : List α) (f : α → ℕ) (i : ℕ) : ℕ :=
  if h : i<xs.length then f xs[i] else 0

theorem coord_get (xs : List α) (f : α → ℕ) {i : ℕ} (hi : i<xs.length) :
    coord xs f i=f xs[i] := dite_eq_left hi

def inventory (T : Plan (Twin b)) (f : Frozen) (xs : List Token) (d : ℕ)
    (extent : Call (Twin b) → ℕ) (side : Bool) (widen : n≤N)
    (rows : (∑ i ∈ range (callsAt (normal r n h) T f xs d).length,
      coord (callsAt (normal r n h) T f xs d) (Call.rows side) i) ≤ if side then N else r)
    (cols : (∑ i ∈ range (callsAt (normal r n h) T f xs d).length,
      coord (callsAt (normal r n h) T f xs d) extent i) ≤ if side then r else N) :
    WMI.Cost.Level r N h side where
  nodes := (callsAt (normal r n h) T f xs d).length
  rows := coord (callsAt (normal r n h) T f xs d) (Call.rows side)
  cols := coord (callsAt (normal r n h) T f xs d) extent
  rowSum := rows
  colSum := cols
  cap := fun i hi => by
    rw [coord_get _ _ hi]
    refine (callsAt_row_cap _ _ _ _ _ _ (List.getElem_mem hi) _).trans ?_
    cases side
    · exact le_rfl
    · exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right h widen) r) 1)

def numeric (side : Bool) (extent : Call (Twin b) → ℕ) (L k : ℕ) (η : ℝ)
    (x : Call (Twin b)) : ℝ :=
  if side then work (extent x) k (Rows.parts (x.rows true) L) η
  else work (x.rows false) k (Rows.parts (extent x) L) η

theorem layer_exact (T : Plan (Twin b)) (f : Frozen) (xs : List Token) (d : ℕ)
    (extent : Call (Twin b) → ℕ) (widen : n≤N)
    (rows : (∑ i ∈ range (callsAt (normal r n h) T f xs d).length,
      coord (callsAt (normal r n h) T f xs d) (Call.rows side) i) ≤ if side then N else r)
    (cols : (∑ i ∈ range (callsAt (normal r n h) T f xs d).length,
      coord (callsAt (normal r n h) T f xs d) extent i) ≤ if side then r else N) :
    let ys := callsAt (normal r n h) T f xs d
    let D := inventory T f xs d extent side widen rows cols
    (∑ i : Fin ys.length, numeric side extent L k η ys[i.val]) =
      ∑ j ∈ range D.nodes, work (small D j) k (Rows.parts (large D j) L) η := by
  intro ys D
  rw [Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro j hj
  have hi : j<ys.length := mem_range.mp hj
  cases side <;>
    simp [numeric, small, large, D, inventory, coord_get _ _ hi, hi, ys]

end
end WMI.Search.Nested.Dispatch

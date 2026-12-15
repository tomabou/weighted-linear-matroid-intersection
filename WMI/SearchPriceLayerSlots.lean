import WMI.SearchPriceTiled

/-! Ceiling overhead is per actual panel rather than per potential
exchange edge. The count is the static cut directory's depth. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.Packed.Tile WMI.Packed Finset
noncomputable section
variable {b L : ℕ}

theorem level_nodes (G : Grid b) (f : Frozen) (xs : List Token) (caps : Budget) (h j p d : ℕ) :
    (callsAt caps (plan G h j p) f xs d).length ≤ 2^d := by
  induction h generalizing j p d f xs with
  | zero => simp [plan,callsAt]
  | succ h ih =>
    cases d with
    | zero => simp [plan,callsAt]
    | succ d =>
      simp only [plan,callsAt,List.length_append,Nat.pow_succ]
      have U := ih (Nested.high f (G.cut (j+2^h))) (Nested.calls (Nested.high f (G.cut (j+2^h))) xs)
        (j+2^h) (p+G.step) d
      have D := ih f (Nested.calls f (Nested.crossings f (G.cut (j+2^h))
        (Nested.result (Nested.high f (G.cut (j+2^h))) xs caps)))
        j (p+delta G h+G.step+G.step+G.step) d
      omega

theorem level_slots (G : Grid b) (f : Frozen) (xs : List Token) (caps : Budget)
    (h j p d : ℕ) (pos : ℕ → ℕ) (pm : Monotone pos)
    (mono : Monotone G.cut) (cut : f.cut=G.cut j) (lanes : 0<L) :
    let ys := callsAt caps (plan G h j p) f xs d
    (∑ i : Fin ys.length, (Rows.parts (CallSize pos ys[i.val]) L:ℝ)) ≤
      (↑(pos (G.cut (j+2^h))-pos (G.cut j)):ℝ)/L+2^d := by
  intro ys
  have hs : (∑ i : Fin ys.length, (CallSize pos ys[i.val]:ℝ)) ≤
    (↑(pos (G.cut (j+2^h))-pos (G.cut j)):ℝ) := by
    have P := level_spans G mono pos pm f xs caps h j p d cut
    rw [← coord_sum] at P
    have E : (∑ i : Fin ys.length, CallSize pos ys[i.val]) = ∑ i∈range ys.length, coord ys (CallSize pos) i := by
      rw [Finset.sum_fin_eq_sum_range]
      rfl
    rw [←E] at P
    exact_mod_cast P
  have C : (ys.length:ℝ)≤2^d := by exact_mod_cast (level_nodes G f xs caps h j p d)
  calc
    _ ≤ ∑ i : Fin ys.length, ((CallSize pos ys[i.val]:ℝ)/L+1) :=
      sum_le_sum (fun _ _ => parts_upper lanes)
    _ = (∑ i : Fin ys.length, (CallSize pos ys[i.val]:ℝ))/L+ys.length := by
      simp [sum_add_distrib,sum_div]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hs (by positivity)) C

end
end WMI.Search.Build

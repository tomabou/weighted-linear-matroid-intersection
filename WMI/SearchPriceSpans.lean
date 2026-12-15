import WMI.SearchPriceLevels

/-! At a fixed level, exact physical interval spans do not overlap.
The theorem also allows repeated padded cut ranks and holes inside a
reserved interval. -/
namespace WMI.Search.Build
open WMI.Search.Cut WMI.Search.Dual WMI.Search.Nested.Dispatch WMI.Search.Recursive
variable {b : ℕ}

def CallSize (pos : ℕ → ℕ) (x : Call (Twin b)) :=
  pos x.graph.cut - pos x.low

theorem level_spans (G : Grid b) (mono : Monotone G.cut)
    (pos : ℕ → ℕ) (pm : Monotone pos)
    (f : Frozen) (xs : List Token) (caps : Budget) (h j p d : ℕ)
    (cut : f.cut=G.cut j) :
    ((callsAt caps (plan G h j p) f xs d).map (CallSize pos)).sum ≤
      pos (G.cut (j+2^h))-pos (G.cut j) := by
  induction h generalizing j p d f xs with
  | zero => simp [plan,callsAt]
  | succ h ih =>
    have right : j+2^h+2^h=j+2^(h+1) := by rw [Nat.pow_succ];omega
    have P : pos (G.cut j) ≤ pos (G.cut (j+2^h)) := pm (mono (Nat.le_add_right _ _))
    have Q : pos (G.cut (j+2^h)) ≤ pos (G.cut (j+2^(h+1))) := pm (mono (by rw [Nat.pow_succ]; have P := Nat.two_pow_pos h; omega))
    cases d with
    | zero =>
      simp only [plan,callsAt,CallSize,Nested.high,cut,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero]
      omega
    | succ d =>
      have U := ih (Nested.high f (G.cut (j+2^h))) (Nested.calls (Nested.high f (G.cut (j+2^h))) xs)
        (j+2^h) (p+G.step) d rfl
      have D := ih f (Nested.calls f (Nested.crossings f (G.cut (j+2^h))
        (Nested.result (Nested.high f (G.cut (j+2^h))) xs caps)))
        j (p+delta G h+G.step+G.step+G.step) d cut
      simp only [plan,callsAt,List.map_append,List.sum_append]
      rw [right] at U
      omega

end WMI.Search.Build

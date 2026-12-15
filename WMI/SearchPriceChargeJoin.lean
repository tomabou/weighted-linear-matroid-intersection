import WMI.SearchPriceRoot

/-! Exact one-trial charge: the reusable native routing theorem covers
all stream-length costs. The only remaining terms may be charged
locally to actual panel dimensions and the inner multiplication. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Nested.Dispatch Finset
variable {b : ℕ}

private theorem map_sum_add {α : Type} (s : List α) (f g : α → ℕ) :
    (s.map (fun x => f x+g x)).sum=(s.map f).sum+(s.map g).sum := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];omega

private theorem map_sum_mul {α : Type} (s : List α) (c : ℕ) (f : α → ℕ) :
    (s.map (fun x => c*f x)).sum=c*(s.map f).sum := by
  induction s with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem map_sum_le {α : Type} (s : List α) (f g : α → ℕ) (H : ∀ x∈s,f x≤g x) :
    (s.map f).sum≤(s.map g).sum := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp H
    exact Nat.add_le_add a (ih b)

theorem grid_meter (M : Bus b (Twin b)) (G : Grid b) (caps : Budget) (p : ℕ)
    (f : Frozen) (ss : List Seed) (bill : Call (Twin b) → ℕ)
    (billLocal : ∀ d<G.height,
      ∀ x ∈ callsAt caps (G.tree p) (Nested.full f) (Nested.roots ss) d,
        M.fee x.panel x.stream ≤ 100*x.stream.length + bill x) :
    G.fee+charge M (G.tree p) f ss caps ≤ stageCheap G f ss caps p+
      ∑ d∈range G.height, ((callsAt caps (G.tree p) (Nested.full f) (Nested.roots ss) d).map bill).sum := by
  let f₀ := Nested.full f
  let xs := Nested.roots ss
  let C := fun d => callsAt caps (G.tree p) f₀ xs d
  have step (d : ℕ) (hd : d∈range G.height) :
      crosses M caps (G.tree p) f₀ xs d ≤
        100*((C d).map (fun x=>x.stream.length)).sum+((C d).map bill).sum := by
    unfold crosses
    have H := map_sum_le (C d) (fun x => M.fee x.panel x.stream)
        (fun x => 100*x.stream.length+bill x) (billLocal _ (mem_range.mp hd))
    rwa [map_sum_add,map_sum_mul] at H
  have layer := sum_le_sum (s:=range G.height) step
  rw [sum_add_distrib,←mul_sum] at layer
  change _ ≤ 100*(∑ d∈range G.height, ((callsAt caps (G.tree p) f₀ xs d).map
    (fun x=>x.stream.length)).sum) + _ at layer
  rw [show (∑ d∈range G.height, ((callsAt caps (G.tree p) f₀ xs d).map
    (fun x=>x.stream.length)).sum) = tapeMass caps (G.tree p) f₀ xs from
      (tape_mass_levels caps G _ 0 p f₀ xs).symm] at layer
  have H := grid_price M caps G G.height 0 p f₀ xs
  change price M caps (G.tree p) f₀ xs = _ at H
  unfold charge stageCheap cheap
  change G.fee+(20*ss.length+price M caps (G.tree p) f₀ xs+
        15*(Nested.result f₀ xs caps).length+27)≤
       routingPrice caps (G.tree p) f₀ xs+100*tapeMass caps (G.tree p) f₀ xs+
       G.fee+20*ss.length+15*(Nested.result f₀ xs caps).length+27+_
  rw [H]
  change (∑ d∈range G.height, crosses M caps (G.tree p) f₀ xs d)≤
    100*tapeMass caps (G.tree p) f₀ xs+
      ∑ d∈range G.height, ((callsAt caps (G.tree p) f₀ xs d).map bill).sum at layer
  simp only [Grid.tree] at layer ⊢
  dsimp only [f₀,xs] at layer ⊢
  omega

end WMI.Search.Build

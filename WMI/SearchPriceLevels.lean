import WMI.SearchBuildGrid

/-! Exact decomposition of the actual dispatcher tariff by depth.
The inputs at a crossing are the capped chronological child packet
stream. No charge is assessed against an arbitrary supplied query list. -/
namespace WMI.Search.Nested.Dispatch
open WMI.Search.Cut WMI.Search.Dual WMI.Search.Recursive
variable {b : ℕ} {α : Type}

structure Call (α : Type) where
  panel : α
  graph : Frozen
  low : ℕ
  stream : List Packet

/-- Lists indexed by actual depth; leaves have no crossing. -/
def callsAt (caps : Budget) : Plan α → Frozen → List Token → ℕ → List (Call α)
  | .leaf ..,_,_,_ => []
  | .node k _ _hi _ B _ _ _lo _,f,xs,0 =>
    [⟨B,high f k,f.cut,result (high f k) xs caps⟩]
  | .node k _ hi _ _ _ _ lo _,f,xs,d+1 =>
    let g := high f k
    let ys := result g xs caps
    let zs := crossings f k ys
    callsAt caps hi g (calls g xs) d ++ callsAt caps lo f (calls f zs) d

/-- The exact non-numerical work in the certified price (leaf work and
the two project/merge routes at each internal vertex). -/
def routingPrice (caps : Budget) : Plan α → Frozen → List Token → ℕ
  | .leaf ..,_,xs => 234*xs.length+47
  | .node k _ hi _ _ _ _ lo _,f,xs =>
    let g := high f k
    let ys := result g xs caps
    let zs := crossings f k ys
    routeFee xs (result g (calls g xs) caps) (routingPrice caps hi g (calls g xs)) +
      routeFee zs (result f (calls f zs) caps) (routingPrice caps lo f (calls f zs))

def crosses (M : Bus b α) (caps : Budget) (T : Plan α) (f : Frozen) (xs : List Token) (d : ℕ) :=
  ((callsAt caps T f xs d).map (fun x => M.fee x.panel x.stream)).sum

open Finset
open WMI.Search.Build

theorem grid_price (M : Bus b (Twin b)) (caps : Budget)
    (G : Grid b) (h j p : ℕ) (f : Frozen) (xs : List Token) :
    price M caps (plan G h j p) f xs =
      routingPrice caps (plan G h j p) f xs +
      ∑ d ∈ range h, crosses M caps (plan G h j p) f xs d := by
  induction h generalizing j p f xs with
  | zero => simp [plan,price,routingPrice]
  | succ h ih =>
    rw [Finset.sum_range_succ']
    simp only [plan,price,routingPrice,crosses,callsAt,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [sum_add_distrib,ih,ih]
    unfold crosses routeFee
    omega

end WMI.Search.Nested.Dispatch

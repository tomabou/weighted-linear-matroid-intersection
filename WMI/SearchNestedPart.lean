import WMI.SearchNestedBind

/-! # Defining one recursive cut without changing the outer boundary -/
namespace WMI.Search.Nested
open Cut Recursive RouteRAM
variable {f : Frozen} {k top : ℕ} {g : DAG} {x : Token} {v : Node} {m : Seen}
variable {p q : Skeleton} {xs : List Token} {ys : List Packet} {caps : Budget}

variable {i : Bool} {a : ℕ} {w : Node}
open Atom

/-- The upper call sees the current interval's columns only. -/
def high (f : Frozen) (k : ℕ) : Frozen where
  adj := f.adj
  rank := f.rank
  decrease := f.decrease
  cols := f.cols.filter (fun x => decide (f.cut ≤ f.rank x))
  distinct := f.distinct.filter _
  spent := f.spent
  cut := k

def expand (f : Frozen) := mixed true (active f.rank f.cut) (forestHigh f)
def series (f : Frozen) (k : ℕ) :=
  Packet.tokens (table (high f k).dag.columns f.dag.support)
def inject (f : Frozen) (k : ℕ) (x : Packet) := forest (expand f) (series f k x)
def above (f : Frozen) (k : ℕ) (v : Node) := decide (k ≤ f.rank v)

theorem bounds (h : v ∈ table (high f k).dag.columns f.dag.support w) :
    f.cut ≤ f.rank v ∧ f.rank v < k := by
  obtain ⟨incols, _⟩ := List.mem_filter.mp h
  obtain ⟨inbase, right⟩ := List.mem_filter.mp incols
  exact ⟨of_decide_eq_true (List.mem_filter.mp inbase).2,of_decide_eq_true right⟩

theorem below_apply (h : Limited f k x) : Below (above f k) (expand f x) := by
  unfold expand mixed
  split
  · rename_i act
    cases x with
    | keep => contradiction
    | plain v | cross v =>
      change Below (above f k) (highCall f v)
      rw [highCall,ite_eq_left (of_decide_eq_true act)]
      exact below_high f.dag v h
  · exact below_emit _ _

theorem below_inject {z : Packet} (h : Legal (high f k) z) :
    Below (above f k) (inject f k z) := by
  refine below_many _ _ ?_
  intro x hx
  apply below_apply
  cases z with
  | seed | frame => cases List.mem_singleton.mp hx;exact h
  | row w =>
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hx
    exact (bounds mem).2

theorem children (h : v ∈ f.dag.highChildren w) : f.cut ≤ f.rank v := by
  cases w with
  | source i s =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp ((f.mem_row _ _ _ _).mp ht).1).2
  | target i t =>
    by_cases hm : f.mate i t = true
    · by_cases hs : f.cut ≤ f.rank (.source (!i) t)
      · simp [Graph.highChildren,Frozen.dag,Frozen.graph,hm,hs] at h
        subst v;exact hs
      · simp [Graph.highChildren,Frozen.dag,Frozen.graph,hm,hs] at h
    · simp [Graph.highChildren,Frozen.dag,Frozen.graph,hm] at h

theorem legal_queries {z : Packet} (h : z ∈ f.dag.queries v) : Legal f z := by
  cases v with
  | source i s =>
    simp only [Graph.queries,List.mem_singleton] at h;subst z;trivial
  | target i t =>
    by_cases hm : f.mate i t = true
    · by_cases hs : f.cut ≤ f.rank (.source (!i) t)
      · simp [Graph.queries,Frozen.dag,Frozen.graph,hm,hs] at h
      · simp [Graph.queries,Frozen.dag,Frozen.graph,hm,hs] at h
        subst z;exact Nat.lt_of_not_ge hs
    · simp [Graph.queries,Frozen.dag,Frozen.graph,hm] at h

theorem split_high (h : k ≤ f.rank v) :
    Separated (above f k) (inject f k) (highTree (high f k).dag v) := by
  induction v using highTree.induct (high f k).dag with
  | case1 v ih =>
    rw [highTree.eq_1]
    refine ⟨decide_eq_true h,sep_many _ _ (fun e _ => below_inject (z:=.frame e) trivial),
      sep_many _ _ (fun w _ => ih w (children w.property)),
      sep_many _ _ (fun _ hz => below_inject (legal_queries hz)),
      below_inject (z:=.frame (.ret v)) trivial⟩

theorem split_many (f : Frozen) (k : ℕ) (xs : List Token) :
    Separated (above f k) (inject f k) (forest (forestHigh (high f k)) xs) := by
  apply sep_many
  intro x _
  cases x with
  | keep e => exact below_inject (z:=.frame e) trivial
  | plain v | cross v =>
    change Separated _ _ (highCall _ v)
    rw [highCall]
    split
    · rename_i h; exact split_high h
    · rename_i h; exact below_inject (z:=.seed v) (Nat.lt_of_not_ge h)

end WMI.Search.Nested

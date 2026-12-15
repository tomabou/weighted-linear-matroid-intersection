import WMI.GXReach

/-!
# From one frozen adjacency relation to the actual split DAG

The frozen relation is sampled before rank partitioning. The single
spent-target bit is checked by the common row predicate, not once per
recursive interval. The split point is arbitrary, even at either extreme.
-/
namespace WMI.Search.Cut

structure Frozen where
  adj : Node → Node → Bool
  rank : Node → Nat
  decrease : ∀ u v, adj u v = true → rank v < rank u
  cols : Seen
  distinct : cols.Nodup
  spent : Bool → Nat → Bool
  cut : Nat

namespace Frozen

variable (f : Frozen)

def part (v : Node) : Node ⊕ Node := if f.cut ≤ f.rank v then .inl v else .inr v

def edge (i : Bool) (s t : Nat) : Bool :=
  f.adj (.source i s) (.target i t) && !f.spent i t

def row (cols : Seen) (i : Bool) (s : Nat) :=
  cols.filterMap fun w =>
    match w with
    | .target j t => if i = j ∧ f.edge i s t = true then some t else none
    | _ => none

theorem mem_row (cols : Seen) (i : Bool) (s t : Nat) :
    t ∈ f.row cols i s ↔ Node.target i t ∈ cols ∧ f.edge i s t = true := by
  rw [row, List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, he⟩
    cases w with
    | source => cases he
    | target j u =>
      simp only at he
      split at he
      next h =>
        cases he
        rw [h.1] at *
        exact ⟨hw,h.2⟩
      next => cases he
  · rintro ⟨hw,he⟩
    exact ⟨_, hw, by simp [he]⟩

def mate (i : Bool) (t : Nat) : Bool := f.adj (.target i t) (.source (!i) t)

def graph : Graph where
  highRow := f.row (f.cols.filter (fun v => decide (f.cut ≤ f.rank v)))
  columns := f.cols.filter (fun v => decide (f.rank v < f.cut))
  crosses := f.edge
  lowRow := f.row f.cols
  highMate := fun i t =>
    if f.mate i t then some (if f.cut ≤ f.rank (.source (!i) t) then .inl t else .inr t)
    else none
  lowMate := fun i t => if f.mate i t ∧ f.rank (.source (!i) t) < f.cut then some t else none

theorem low_decrease (u v : Node) (h : v ∈ f.graph.lowChildren u) : f.rank v < f.rank u := by
  apply f.decrease
  cases u with
  | source i s =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact (Bool.and_eq_true _ _ |>.mp ((f.mem_row _ _ _ _).mp ht).2).1
  | target i t =>
    by_cases hm : f.mate i t = true ∧ f.rank (.source (!i) t) < f.cut
    · simp only [Graph.lowChildren, graph, ite_eq_left hm, List.mem_singleton] at h
      subst v; exact hm.1
    · simp only [Graph.lowChildren, graph, ite_eq_right hm, List.not_mem_nil] at h

theorem high_decrease (u v : Node) (h : v ∈ f.graph.highChildren u) : f.rank v < f.rank u := by
  apply f.decrease
  cases u with
  | source i s =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact (Bool.and_eq_true _ _ |>.mp ((f.mem_row _ _ _ _).mp ht).2).1
  | target i t =>
    by_cases hm : f.mate i t = true
    · by_cases hs : f.cut ≤ f.rank (.source (!i) t)
      · simp [Graph.highChildren,graph,hm,hs] at h
        subst v; exact hm
      · simp [Graph.highChildren,graph,hm,hs] at h
    · simp [Graph.highChildren,graph,hm] at h

def dag : DAG where
  toGraph := f.graph
  distinct := f.distinct.filter _
  hRank := f.rank
  lRank := f.rank
  hDecrease := f.high_decrease
  lDecrease := f.low_decrease

variable {f} {ss : List Seed} {i : Bool} {s t : Nat}

/-- The target is queried in exactly the appropriate region: high, low
or a cross row. A spent target does not satisfy the edge premise. -/
theorem exchange (hs : Reach.Path f.dag ss (f.part (.source i s)))
    (ht : Node.target i t ∈ f.cols) (he : f.edge i s t = true) :
    Reach.Path f.dag ss (f.part (.target i t)) := by
  by_cases hu : f.cut ≤ f.rank (.source i s)
  · rw [part,ite_eq_left hu] at hs
    by_cases hv : f.cut ≤ f.rank (.target i t)
    · rw [part,ite_eq_left hv]
      apply Reach.Path.high _ _ hs
      refine List.mem_map.mpr ⟨t, (f.mem_row _ _ _ _).mpr ⟨?_,he⟩,rfl⟩
      exact List.mem_filter.mpr ⟨ht,decide_eq_true hv⟩
    · rw [part,ite_eq_right hv]
      apply Reach.Path.cut _ _ hs
      refine ⟨.row (.source i s), by simp [Graph.queries],
        .cross (.target i t), ?_, by simp [Reach.calls]⟩
      apply List.mem_map.mpr
      refine ⟨.target i t,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
      · exact List.mem_filter.mpr ⟨ht,decide_eq_true (Nat.lt_of_not_ge hv)⟩
      · simpa [Graph.support, dag, graph] using he
  · have hlt := f.decrease _ _ ((Bool.and_eq_true _ _).mp
      (show (f.adj (.source i s) (.target i t) && !f.spent i t) = true from he)).1
    have hv : ¬ f.cut ≤ f.rank (.target i t) := by omega
    rw [part,ite_eq_right hu] at hs
    rw [part,ite_eq_right hv]
    apply Reach.Path.low _ _ hs
    exact List.mem_map.mpr ⟨t,(f.mem_row _ _ _ _).mpr ⟨ht,he⟩,rfl⟩

theorem follow (hp : Reach.Path f.dag ss (f.part (.target i t))) (hm : f.mate i t = true) :
    Reach.Path f.dag ss (f.part (.source (!i) t)) := by
  by_cases hu : f.cut ≤ f.rank (.target i t)
  · rw [part,ite_eq_left hu] at hp
    by_cases hv : f.cut ≤ f.rank (.source (!i) t)
    · rw [part,ite_eq_left hv]
      apply Reach.Path.high _ _ hp
      simp [Graph.highChildren,dag,graph,hm,hv]
    · rw [part,ite_eq_right hv]
      apply Reach.Path.cut _ _ hp
      exact ⟨.seed (.source (!i) t),by simp [Graph.queries,dag,graph,hm,hv],
        .plain (.source (!i) t),by simp [Packet.tokens],by simp [Reach.calls]⟩
  · have hlt : f.rank (.source (!i) t) < f.rank (.target i t) := f.decrease _ _ hm
    have hv : ¬ f.cut ≤ f.rank (.source (!i) t) := by omega
    rw [part,ite_eq_right hu] at hp
    rw [part,ite_eq_right hv]
    apply Reach.Path.low _ _ hp
    simp [Graph.lowChildren,dag,graph,hm,Nat.lt_of_not_ge hv]

theorem terminal (h : f.mate true t = false) : Reach.Terminal f.dag (f.part (.target true t)) := by
  unfold part
  split <;> simp [Reach.Terminal,dag,graph,h]

theorem screen (f : Frozen) (i : Bool) (s t : Nat) (h : f.spent i t = true) :
    t ∉ f.dag.highRow i s ∧ t ∉ f.dag.lowRow i s ∧ f.dag.crosses i s t = false := by
  simp [dag,graph,mem_row,edge,h]

end Frozen
end WMI.Search.Cut


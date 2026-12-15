import WMI.SearchStack
import WMI.GXCut

/-!
# Unpartitioning the chosen stack

In a frozen graph a successful stack contains only real adjacency arcs.
For every exchange the target was unspent at this epoch's start. A mate
uses the identical label on the opposite side. Strict decrease across both
halves implies uniqueness of slot occurrences in the path.
-/
namespace WMI.Search.Cut.Frozen
open WMI.Search.Stack

variable {f : Frozen} {ss : List Seed}

def Available (f : Frozen) : Node → Prop
  | .source _ _ => True
  | .target i t => f.spent i t = false

def RealEdge (f : Frozen) (u v : Node) :=
  f.adj u v = true ∧ f.Available v

theorem real_exchange {i : Bool} {s t : Nat} (e : f.edge i s t = true) :
    f.RealEdge (.source i s) (.target i t) := by
  simpa [edge, RealEdge, Available] using e

theorem real_low {u v : Node} (h : v ∈ f.dag.lowChildren u) : f.RealEdge u v := by
  cases u with
  | source i s =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact real_exchange ((f.mem_row _ _ _ _).mp ht).2
  | target i t =>
    by_cases hm : f.mate i t = true ∧ f.rank (.source (!i) t) < f.cut
    · simp [Graph.lowChildren, dag, graph, hm] at h
      subst v
      exact ⟨hm.1, trivial⟩
    · simp [Graph.lowChildren, dag, graph, hm] at h

theorem real_high {u v : Node} (h : v ∈ f.dag.highChildren u) : f.RealEdge u v := by
  cases u with
  | source i s =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact real_exchange ((f.mem_row _ _ _ _).mp ht).2
  | target i t =>
    by_cases hm : f.mate i t = true
    · by_cases hp : f.cut ≤ f.rank (.source (!i) t)
      · simp [Graph.highChildren, dag, graph, hm, hp] at h
        subst v
        exact ⟨hm, trivial⟩
      · simp [Graph.highChildren, dag, graph, hm, hp] at h
    · simp [Graph.highChildren, dag, graph, hm] at h

theorem real_cross {u v : Node} (h : Reach.cross f.dag u v) :
    f.RealEdge u v ∧ f.rank v < f.cut := by
  obtain ⟨p,hp,a,ha,hv⟩ := h
  cases u with
  | source i s =>
    simp [Graph.queries] at hp
    subst p
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    simp [Reach.calls] at hv
    subst v
    obtain ⟨hcol,hact⟩ := List.mem_filter.mp hw
    have hlt : f.rank w < f.cut := of_decide_eq_true (List.mem_filter.mp hcol).2
    refine ⟨?_, hlt⟩
    cases w with
    | source => simp [Graph.support] at hact
    | target j t =>
      simp [Graph.support] at hact
      obtain ⟨rfl,he⟩ := hact
      exact real_exchange he
  | target i t =>
    by_cases hm : f.mate i t = true
    · by_cases hh : f.cut ≤ f.rank (.source (!i) t)
      · simp [Graph.queries,dag,graph,hm,hh] at hp
      · simp [Graph.queries,dag,graph,hm,hh] at hp
        subst p
        simp [Packet.tokens] at ha
        subst a
        simp [Reach.calls] at hv
        subst v
        exact ⟨⟨hm,trivial⟩,Nat.lt_of_not_ge hh⟩
    · simp [Graph.queries,dag,graph,hm] at hp

inductive Trail (f : Frozen) (ss : List Seed) : Seen → Prop
  | root (j : Nat) (v : Vertex) (h : (j,v) ∈ ss) : Trail f ss [forget v]
  | step {u v : Node} {rest : Seen} (path : Trail f ss (u::rest))
      (edge : f.RealEdge u v) : Trail f ss (v :: u :: rest)

theorem Trail.ordered {xs : Seen} (t : f.Trail ss xs) :
    xs.Pairwise (fun a b => f.rank a < f.rank b) := by
  induction t with
  | root => simp
  | @step u v rest path edge ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro w hw
    have h := f.decrease _ _ edge.1
    rcases List.mem_cons.mp hw with e | e
    · subst w; exact h
    · exact Nat.lt_trans h ((List.pairwise_cons.mp ih).1 _ e)

theorem Trail.unique {xs : Seen} (t : f.Trail ss xs) : xs.Nodup :=
  t.ordered.imp (fun e => by intro h; subst_vars; omega)

def CorrectRegion (f : Frozen) : Vertex → Prop
  | .inl _ => True
  | .inr v => f.rank v < f.cut

theorem unpack {vs : List Vertex} (reg : ∀ j v, (j,v) ∈ ss → f.CorrectRegion v)
    (path : Chain f.dag ss vs) :
    f.Trail ss (vs.map forget) ∧ ∀ v ∈ vs, f.CorrectRegion v := by
  induction path with
  | seed j v h => exact ⟨.root j v h, by simpa using reg _ _ h⟩
  | high _ h ih =>
    refine ⟨.step ih.1 (real_high h), ?_⟩
    rw [List.forall_mem_cons]
    exact ⟨trivial, ih.2⟩
  | @low u v rest prev h ih =>
    refine ⟨.step ih.1 (real_low h), ?_⟩
    rw [List.forall_mem_cons]
    exact ⟨Nat.lt_trans (f.low_decrease _ _ h)
        (ih.2 (.inr u) (List.mem_cons_self ..)), ih.2⟩
  | cross _ h ih =>
    refine ⟨.step ih.1 (real_cross h).1, ?_⟩
    rw [List.forall_mem_cons]
    exact ⟨(real_cross h).2, ih.2⟩

theorem no_mate {v : Vertex} (reg : f.CorrectRegion v) (endHere : Reach.Terminal f.dag v) :
    ∃ t, forget v = .target true t ∧ f.mate true t = false := by
  obtain ⟨t,h⟩ := terminal_tag endHere
  refine ⟨t,h,?_⟩
  by_cases hm : f.mate true t = true
  · have ht : f.rank (.source false t) < f.rank (.target true t) := f.decrease _ _ hm
    cases v with
    | inl u =>
      change u = _ at h
      subst u
      simp [Reach.Terminal,dag,graph,hm] at endHere
    | inr u =>
      change u = _ at h
      subst u
      have hl : f.rank (.source false t) < f.cut := Nat.lt_trans ht reg
      simp [Reach.Terminal,dag,graph,hm,hl] at endHere
  · simp [hm]

theorem successful {stack : Seen} (reg : ∀ j v, (j,v) ∈ ss → f.CorrectRegion v)
    (path : Won f.dag ss stack) :
    f.Trail ss stack ∧ stack.Nodup ∧
      ∃ t, stack.head? = some (.target true t) ∧ f.mate true t = false := by
  obtain ⟨v,rest,chain,terminal,rfl⟩ := path
  have hp := unpack reg chain
  obtain ⟨t,ht,hm⟩ := no_mate (hp.2 v (List.mem_cons_self ..)) terminal
  exact ⟨hp.1, hp.1.unique, t, by simp [ht], hm⟩

end WMI.Search.Cut.Frozen


import WMI.SearchNestedRoot

/-! # Final return: remove only root row records, retaining every marker -/
namespace WMI.Search.Nested
open Cut Recursive RouteRAM
variable {f : Frozen} {k top : ℕ} {g : DAG} {x : Token} {v : Node} {m : Seen}
variable {p q : Skeleton} {xs : List Token} {ys : List Packet} {caps : Budget}

variable {i : Bool} {a : ℕ} {w : Node}
open Atom

variable {ss : List Seed}

def Same (p : Skeleton) (q : Local) : Prop :=
  ∀ m, erase (scan p m).1 = (scan q m).1.map Packet.frame ∧ (scan p m).2=(scan q m).2

theorem Same.seq {p q : Skeleton} {u v : Local}
    (x : Same p u) (y : Same q v) : Same (.seq p q) (.seq u v) := by
  intro m
  simp only [scan,erase_append,(x m).1,(x m).2,(y _).1,(y _).2,List.map_append, and_self]

theorem Same.guard {p : Skeleton} {u : Local} (x : Same p u) (v : Node) :
    Same (.guard v p) (.guard v u) := by
  intro m
  simp only [scan]
  split
  · exact ⟨rfl,rfl⟩
  · exact x _

theorem same_many {α : Type} (P : α → Skeleton) (Q : α → Local) (ls : List α)
    (h : ∀ x ∈ ls, Same (P x) (Q x)) : Same (forest P ls) (forest Q ls) := by
  induction ls with
  | nil => exact fun _ => ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    exact a.seq (ih b)

theorem members (h : f.rank v < f.cut) :
    (full f).dag.highChildren v=f.dag.lowChildren v ∧
    opening (fun i t => ((full f).dag.highMate i t).isSome) v =
      opening (fun i t => (f.dag.lowMate i t).isSome) v := by
  cases v with
  | source i g => simp [Graph.highChildren,Graph.lowChildren,opening,Frozen.dag,Frozen.graph,full];rfl
  | target i t =>
    by_cases hit : f.mate i t=true
    · have rank : f.rank (.source (!i) t) < f.cut := (f.decrease _ _ hit).trans h
      have he : (full f).mate i t=f.mate i t := rfl
      simp [Graph.highChildren,Graph.lowChildren,opening,Frozen.dag,Frozen.graph,he,hit,rank,
        show (full f).cut=0 from rfl]
    · have he : (full f).mate i t=f.mate i t := rfl
      simp [Graph.highChildren,Graph.lowChildren,opening,Frozen.dag,Frozen.graph,he,hit]

theorem same_tail (f : Frozen) (v : Node) :
    Same (tail (full f) v) (.emit (.ret v)) := by
  intro m
  cases v with
  | source => exact ⟨rfl,rfl⟩
  | target i t =>
    have e : (full f).dag.queries (.target i t) = [] := by
      by_cases hit : (full f).mate i t=true <;>
        simp [Graph.queries,Frozen.dag,Frozen.graph,hit,show (full f).cut=0 from rfl]
    rw [tail,e]
    exact ⟨rfl,rfl⟩

theorem same_body (h : f.rank v < f.cut) :
    Same (highTree (full f).dag v) (visit (lowBody f.dag) v) := by
  induction v using highTree.induct (full f).dag with
  | case1 v ih =>
    obtain ⟨children,opening'⟩ := members h
    rw [highTree.eq_1 (v:=v),visit,lowBody.eq_1 (v:=v),
      Atom.nodes,Atom.nodes (F:=fun w => .guard w (lowBody f.dag w)),←children,opening']
    apply Same.guard
    refine (same_many _ _ _ (fun _ _ _ => ⟨rfl,rfl⟩)).seq
      ((same_many _ _ _ ?_).seq (same_tail _ _))
    exact fun w hw => ih ⟨w,hw⟩ (((full f).dag.hDecrease _ _ hw).trans h)

theorem same_call (ok : Limited f f.cut x) :
    let z := Search.expand (lowBody f.dag) m x
    let y := scan (expand (full f) x) m
    erase y.1=flatten z.1 ∧ y.2=z.2 := by
  cases x with
  | keep e => rcases e with _|_|_|_|_|(_|_) <;> exact ⟨rfl,rfl⟩
  | cross v | plain v =>
    have he := same_body (v:=v) (f:=f) ok m
    have zero : (full f).cut=0 := rfl
    simpa only [expand,mixed,active,zero,Nat.zero_le,decide_true,ite_true,forestHigh,
      highCall,Search.expand,flatten,List.map_map,Function.comp_def,Tick.event] using he

theorem same_stream (ok : ∀ x ∈ xs, Limited f f.cut x) :
    let z := splice (lowBody f.dag) m xs
    let y := scan (forest (expand (full f)) xs) m
    erase y.1=flatten z.1 ∧ y.2=z.2 := by
  induction xs generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨e,g⟩ := same_call (f:=f) (m:=m) (x:=x) hx
    obtain ⟨a,b⟩ := ih (m:=(Search.expand (lowBody f.dag) m x).2) rest
    simp only [forest,scan,splice,erase_append,e,g,a,b,flatten,List.map_append,and_self]


theorem classified (ok : Correct f ss) : SplitRoots f ss := by
  rintro ⟨i,a|a⟩ hm v hv
  · contradiction
  · cases hv
    have h := ok _ hm
    by_cases lo : f.cut ≤ f.rank a
    · simp [Frozen.part,Stack.forget,Sum.elim,lo] at h
    · exact Nat.lt_of_not_ge lo

def unpack (caps : Budget) (ys : List Packet) :=
  if Trim.accepted caps ys then
    some (ys.filterMap (fun y => match y with | .frame e => some e | _ => none)) else none

theorem unpack_ticks (caps : Budget) (ts : List Tick) :
    unpack caps (clip Packet.cost caps (flatten ts)) = Search.commit caps ts := by
  rw [unpack,RouteRAM.accepts,Atom.clip_map,Trim.commit_packets]
  have e (ws : List Tick) :
      (flatten ws).filterMap (fun y => match y with | .frame e => some e | _ => none) =
        ws.map Tick.event := by
    induction ws <;> simp [flatten] at *
  rw [e];rfl

/-- The nested program projects away row requests at the very last
handoff only. There are no escaped seed records on that tape. -/
theorem outer (h : Ordered f) (ok : Correct f ss) (caps : Budget) :
    let ys := result (full f) (roots ss) caps
    let ts := splice (lowBody f.dag) []
      (firstRows f.dag.columns f.dag.support [] (highStream f.dag ss [] caps))
    erase ys = clip Packet.cost caps (flatten ts.1) ∧
      Search.commit caps ts.1 = epoch caps f.dag ss [] [] := by
  intro ys ts
  have valid : ∀ x ∈ firstRows f.dag.columns f.dag.support [] (highStream f.dag ss [] caps),
      Limited f f.cut x := all_limited (high_legal (classified ok))
  constructor
  · unfold ys
    rw [root_cut h ok,erase_clip]
    exact congrArg (clip Packet.cost caps) (same_stream (m:=[]) valid).1
  · exact (output_eq caps f _).symm

theorem epoch_result (h : Ordered f) (ok : Correct f ss) (caps : Budget) :
    unpack caps (erase (result (full f) (roots ss) caps)) = epoch caps f.dag ss [] [] := by
  obtain ⟨e,g⟩ := outer h ok caps
  rw [e,unpack_ticks,g]

end WMI.Search.Nested

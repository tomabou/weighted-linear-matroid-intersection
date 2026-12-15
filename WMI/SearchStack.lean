import WMI.GXReach
import WMI.SearchRecursive

/-!
# Extracting the actual successful stack, not just a success flag

The executable parser below consumes the untagged event stream. Every
return has to identify the precise vertex on top. At the first success
it returns the active root-to-terminal chain in reverse order. The
high/low side witness is needed only in the proof.
-/
namespace WMI.Search.Stack

abbrev Vertex := Node ⊕ Node
def forget : Vertex → Node := Sum.elim id id

inductive Chain (g : DAG) (ss : List Seed) : List Vertex → Prop
  | seed (serial : Nat) (v : Vertex) (h : (serial,v) ∈ ss) : Chain g ss [v]
  | high {u v : Node} {xs : List Vertex} (prev : Chain g ss (.inl u :: xs))
      (edge : v ∈ g.highChildren u) : Chain g ss (.inl v :: .inl u :: xs)
  | low {u v : Node} {xs : List Vertex} (prev : Chain g ss (.inr u :: xs))
      (edge : v ∈ g.lowChildren u) : Chain g ss (.inr v :: .inr u :: xs)
  | cross {u v : Node} {xs : List Vertex} (prev : Chain g ss (.inl u :: xs))
      (edge : Reach.cross g u v) : Chain g ss (.inr v :: .inl u :: xs)

def Won (g : DAG) (ss : List Seed) (stack : Seen) : Prop :=
  ∃ v rest, Chain g ss (v :: rest) ∧ Reach.Terminal g v ∧
    stack = (v :: rest).map forget

inductive Result
  | active (stack : Seen)
  | won (stack : Seen)
  | malformed
  deriving DecidableEq, Repr

def read (s : Seen) : List Event → Result
  | [] => .active s
  | .marker _ :: es | .reject _ _ :: es => read s es
  | .enter i j :: es => read (.source i j :: s) es
  | .expose i j :: es => read (.target i j :: s) es
  | .success j :: _ => if s.head? = some (.target true j) then .won s else .malformed
  | .ret v :: es => if s.head? = some v then read s.tail es else .malformed

theorem read_append (s : Seen) (xs ys : List Event) :
    read s (xs ++ ys) =
      match read s xs with
      | .active t => read t ys
      | .won t => .won t
      | .malformed => .malformed := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    cases e <;> simp only [List.cons_append, read] <;>
      first | exact ih _ | split <;> first | rfl | exact ih _

variable {g : DAG} {ss : List Seed} {s t u : Seen} {xs ys : List Event}

def Good (g : DAG) (ss : List Seed) (s : Seen) (xs : List Event) (t : Seen) :=
  read s xs = .active t ∨ ∃ stack, read s xs = .won stack ∧ Won g ss stack

theorem idle (g : DAG) (ss : List Seed) (s : Seen) : Good g ss s [] s := Or.inl rfl

theorem Good.join (a : Good g ss s xs t) (b : Good g ss t ys u) :
    Good g ss s (xs ++ ys) u := by
  unfold Good
  rw [read_append]
  rcases a with ha | ⟨stack, ha, hw⟩
  · rw [ha]
    exact b
  · rw [ha]
    exact Or.inr ⟨stack, rfl, hw⟩

theorem Good.after (a : Good g ss s xs t) (b : read t ys = .active u) :
    Good g ss s (xs ++ ys) u := a.join (Or.inl b)

theorem enter {v : Vertex} {rest : List Vertex}
    (path : Chain g ss (v :: rest)) (paired : Bool → Nat → Bool)
    (endHere : ∀ j, forget v = .target true j → paired true j = false → Reach.Terminal g v) :
    Good g ss (rest.map forget) (opening paired (forget v)) ((v :: rest).map forget) := by
  cases e : forget v with
  | source i j => simp [e, opening, Good, read]
  | target i j =>
    cases i with
    | false =>
      by_cases hp : paired false j = true <;> simp [opening, hp, Good, read, e]
    | true =>
      by_cases hp : paired true j = true
      · simp [opening, hp, Good, read, e]
      · exact Or.inr ⟨(v :: rest).map forget,
          by simp [opening, hp, read, e], v, rest, path, endHere j e (by simp [hp]), rfl⟩

theorem finish {v : Vertex} {rest : List Vertex} {f : Bool → Nat → Bool}
    (head : Good g ss (rest.map forget) (opening f (forget v)) ((v :: rest).map forget))
    (body : Good g ss ((v :: rest).map forget) xs ((v :: rest).map forget)) :
    Good g ss (rest.map forget) (opening f (forget v) ++ (xs ++ [.ret (forget v)]))
      (rest.map forget) :=
  head.join (body.after (by simp [read]))

private theorem low_forest {α : Type} (vs : List α) (f : α → Local)
    (ih : ∀ v l, Good g ss s (scan (f v) l).1 s) (l : Seen) :
    Good g ss s (scan (forest f vs) l).1 s := by
  induction vs generalizing l with
  | nil => exact idle _ _ _
  | cons v vs hh => exact (ih v l).join (hh _)

theorem low_tree {v : Node} {rest : List Vertex}
    (path : Chain g ss (.inr v :: rest)) (l : Seen) :
    Good g ss (rest.map forget) (scan (visit (lowBody g) v) l).1 (rest.map forget) := by
  induction v using lowBody.induct g generalizing rest l with
  | case1 v ih =>
    rw [visit, scan]
    split
    · exact idle _ _ _
    · rw [lowBody.eq_1, scan.eq_4, scan_forest, scan.eq_4, scan.eq_2]
      have he := enter path (fun i t => (g.lowMate i t).isSome) (by
        intro j h he
        change v = .target true j at h
        subst v
        simpa [Reach.Terminal] using he)
      let f := fun w : {w // w ∈ g.lowChildren v} => visit (lowBody g) w.val
      exact finish he (low_forest (g.lowChildren v).attach f
        (fun w t => ih w (.low path w.property) t) (v::l))

private def printed (g : DAG) (p : Skeleton) (h l : Seen) :=
  (direct (lowBody g) (materialize (table g.columns g.support) p) h l).2.1.map Tick.event

private theorem join_print {p q : Skeleton}
    (a : ∀ h l, Good g ss s (printed g p h l) t)
    (b : ∀ h l, Good g ss t (printed g q h l) u)
    (h l : Seen) : Good g ss s (printed g (.seq p q) h l) u := by
  simp only [printed, materialize, direct, List.map_append]
  exact (a h l).join (b _ _)

private theorem high_forest {α : Type} (vs : List α) (f : α → Skeleton)
    (ih : ∀ v ∈ vs, ∀ h l, Good g ss s (printed g (f v) h l) s)
    (h l : Seen) : Good g ss s (printed g (forest f vs) h l) s := by
  induction vs generalizing h l with
  | nil => exact idle _ _ _
  | cons v vs hh =>
    rw [List.forall_mem_cons] at ih
    exact join_print ih.1 (hh ih.2) h l

private theorem high_emit (g : DAG) (es : List Event) (h l : Seen) :
    direct (lowBody g) (materialize (table g.columns g.support)
      (forest (fun e => .emit (.frame e)) es)) h l = (h, es.map Tick.high, l) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [forest, materialize, Packet.tokens, direct, expand, List.map_cons,
      List.append_nil, List.singleton_append]
    rw [ih]

private theorem cross_visits {v : Node} {rest : List Vertex}
    (path : Chain g ss (.inl v :: rest)) (ys : List Token)
    (obligation : ∀ a ∈ ys, (∃ w, a = .cross w ∨ a = .plain w) ∧
      ∀ w ∈ Reach.calls a, Reach.cross g v w)
    (h l : Seen) :
    let s := (.inl v :: rest : List Vertex).map forget
    Good g ss s ((direct (lowBody g) (forest Tree.emit ys) h l).2.1.map Tick.event) s := by
  induction ys generalizing h l with
  | nil => exact idle _ _ _
  | cons a ys ih =>
    rw [List.forall_mem_cons] at obligation
    obtain ⟨⟨⟨w, he⟩,hc⟩, old⟩ := obligation
    have hi : Good g ss ((.inl v :: rest : List Vertex).map forget)
        ((expand (lowBody g) l a).1.map Tick.event) ((.inl v :: rest : List Vertex).map forget) := by
      have hm : w ∈ Reach.calls a := by rcases he with rfl | rfl <;> simp [Reach.calls]
      have hh := low_tree (.cross path (hc w hm)) l
      rcases he with rfl | rfl <;>
        simpa [expand, List.map_map, Function.comp_def, Tick.event] using hh
    simp only [forest, direct, List.map_append]
    exact hi.join (ih old _ _)

private theorem cross_queries {v : Node} {rest : List Vertex}
    (path : Chain g ss (.inl v :: rest)) (h l : Seen) :
    let s := (.inl v :: rest : List Vertex).map forget
    Good g ss s (printed g (forest Tree.emit (g.queries v)) h l) s := by
  apply high_forest
  intro a ha h' l'
  apply cross_visits path
  intro t ht
  refine ⟨?_, fun w hw => ⟨a,ha,t,ht,hw⟩⟩
  cases a with
  | frame =>
    simp only [Graph.queries] at ha
    split at ha <;> first | simp at ha | split at ha <;> simp at ha
  | seed w => exact ⟨w, Or.inr (List.mem_singleton.mp ht)⟩
  | row r =>
    obtain ⟨w,_,he⟩ := List.mem_map.mp ht
    exact ⟨w,Or.inl he.symm⟩

theorem high_tree {v : Node} {rest : List Vertex}
    (path : Chain g ss (.inl v :: rest)) (h l : Seen) :
    Good g ss (rest.map forget) (printed g (highTree g v) h l) (rest.map forget) := by
  induction v using highTree.induct g generalizing rest h l with
  | case1 v ih =>
    rw [highTree.eq_1]
    unfold printed
    rw [materialize, direct]
    split
    · exact idle _ _ _
    · have he := enter path (fun i t => (g.highMate i t).isSome) (by
        intro j h he
        change v = .target true j at h
        subst v
        simpa [Reach.Terminal] using he)
      let f := fun w : {w // w ∈ g.highChildren v} => highTree g w.val
      have mid := high_forest (g.highChildren v).attach f
        (fun w _ => ih w (.high path w.property))
      have ending : ∀ h l, Good g ss ((.inl v :: rest : List Vertex).map forget)
          (printed g (.emit (.frame (.ret v))) h l) (rest.map forget) := by
        intro h l
        exact Or.inl (by simp [printed, materialize, Packet.tokens, forest, direct,
          expand, Tick.event, forget, read])
      have start : ∀ h l, Good g ss (rest.map forget)
          (printed g (forest (fun e => .emit (.frame e))
            (opening (fun i t => (g.highMate i t).isSome) v)) h l)
          ((.inl v :: rest : List Vertex).map forget) := by
        intro h l
        rw [printed, high_emit]
        simpa [List.map_map, Function.comp_def, Tick.event, forget] using he
      exact join_print start (join_print mid (join_print (cross_queries path) ending)) _ _

theorem reference_stack (g : DAG) (ss : List Seed) (h l : Seen) :
    Good g ss [] ((reference g ss h l).map Tick.event) [] := by
  apply high_forest
  intro a ha
  rcases a with ⟨serial, v | v⟩
  · exact join_print (fun _ _ => Or.inl rfl) (high_tree (.seed serial _ ha))
  · intro h' l'
    have hx := low_tree (g:=g) (.seed serial _ ha) l'
    simpa [printed, seedPlan, materialize, Packet.tokens, forest,
      direct, expand, List.map_map, Function.comp_def, Tick.event, Good, read] using hx

theorem read_answer (s : Seen) (ts : List Tick) :
    read s (answer ts) = read s (ts.map Tick.event) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [answer, List.map_cons]
    unfold total
    cases t.event <;> simp [cost, read, ih]

theorem no_active (s : Seen) (events : List Event)
    (hit : ∃ e ∈ events, cost e = .win) (t : Seen) :
    read s events ≠ .active t := by
  induction events generalizing s with
  | nil => simp at hit
  | cons e es ih =>
    by_cases he : cost e = .win
    · cases e <;> simp [cost] at he
      simp only [read]
      split <;> simp
    · have tail : ∃ e ∈ es, cost e = .win := by
        obtain ⟨u,hu,hc⟩ := hit
        rcases List.mem_cons.mp hu with h|h
        · subst u; contradiction
        · exact ⟨u,h,hc⟩
      cases e <;> simp only [read] <;>
        first | exact ih _ tail | split <;> first | exact ih _ tail | simp

theorem answer_stack (g : DAG) (ss : List Seed) (h l : Seen)
    (hit : ∃ e ∈ answer (reference g ss h l), cost e = .win) :
    ∃ stack, read [] (answer (reference g ss h l)) = .won stack ∧ Won g ss stack := by
  have valid := reference_stack g ss h l
  unfold Good at valid
  rw [← read_answer] at valid
  exact valid.resolve_left (no_active _ _ hit _)

theorem doubling_stack {r n cap : Nat} {events : List Event}
    {h l : Seen} (hr : 0 < r)
    (ha : quantity false (reference g ss h l) ≤ r)
    (hb : quantity true (reference g ss h l) ≤ n)
    (result : doubling r n g ss h l = some (cap,events))
    (hit : ∃ e ∈ events, cost e = .win) :
    ∃ stack, read [] events = .won stack ∧ Won g ss stack := by
  obtain ⟨_,hres,_⟩ := certified_doubling hr g ss h l ha hb
  rw [result] at hres
  have he := (Prod.mk.inj (Option.some.inj hres)).2
  subst events
  exact answer_stack _ _ _ _ hit

abbrev Exchange := Bool × Nat × Nat

/-- Exchange list in stack order, i.e. terminal first. -/
def back : List Exchange → Seen
  | [] => []
  | (i,s,t) :: more => .target i t :: .source i s :: back more

def parse : Seen → Option (List Exchange)
  | [] => some []
  | .target i t :: .source j s :: more =>
    if i = j then (parse more).map ((i,s,t) :: ·) else none
  | _ => none

def exchanges (events : List Event) : Option (List Exchange) :=
  match read [] events with
  | .won stack => (parse stack).map List.reverse
  | _ => none

theorem parse_back (pairs : List Exchange) : parse (back pairs) = some pairs := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,s,t⟩
    simp [back, parse, ih]

/-- A valid completed stack starts with a left exchange and has an even,
nonzero number of alternating exchange triples. -/
inductive Alternating : List Exchange → Bool → Prop
  | start : Alternating [] false
  | append {ps : List Exchange} {i : Bool} (old : Alternating ps i) (s t : Nat) :
      Alternating ((i,s,t) :: ps) (!i)

theorem Alternating.parity {ps : List Exchange} {i : Bool} (p : Alternating ps i) :
    ps.length % 2 = if i then 1 else 0 := by
  induction p with
  | start => rfl
  | @append ps i _ s t ih => cases i <;> simp at ih ⊢ <;> omega

inductive Shape : Seen → Prop
  | pushing {ps : List Exchange} {i : Bool} (old : Alternating ps i) (s : Nat) :
      Shape (.source i s :: back ps)
  | matched {ps : List Exchange} {i : Bool} (old : Alternating ps i) (s t : Nat) :
      Shape (.target i t :: .source i s :: back ps)

inductive Adj : Node → Node → Prop
  | exchange (i : Bool) (s t : Nat) : Adj (.source i s) (.target i t)
  | mate (i : Bool) (t s : Nat) : Adj (.target i t) (.source (!i) s)

theorem Shape.extend {a b : Node} {rest : Seen} (h : Shape (a :: rest))
    (e : Adj a b) : Shape (b :: a :: rest) := by
  cases e with
  | exchange i s t =>
    cases h with
    | pushing old => exact .matched old s t
  | mate i t s =>
    cases h with
    | matched old v => exact .pushing (.append old v t) s

theorem high_adj {u v : Node} (h : v ∈ g.highChildren u) : Adj u v := by
  cases u with
  | source i s =>
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact .exchange i s t
  | target i t =>
    simp only [Graph.highChildren] at h
    split at h <;> simp at h
    subst v; exact .mate _ _ _

theorem low_adj {u v : Node} (h : v ∈ g.lowChildren u) : Adj u v := by
  cases u with
  | source i s =>
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    exact .exchange i s t
  | target i t =>
    simp only [Graph.lowChildren] at h
    split at h <;> simp at h
    subst v; exact .mate _ _ _

theorem cross_adj {u v : Node} (h : Reach.cross g u v) : Adj u v := by
  obtain ⟨p,hp,t,ht,hv⟩ := h
  cases u with
  | source i s =>
    simp [Graph.queries] at hp
    subst p
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    simp [Reach.calls] at hv
    subst v
    have hh := (List.mem_filter.mp hw).2
    cases w with
    | source => simp [Graph.support] at hh
    | target j u =>
      simp [Graph.support] at hh
      obtain ⟨rfl,_⟩ := hh
      exact .exchange i s u
  | target i t =>
    simp only [Graph.queries] at hp
    split at hp <;> simp at hp
    subst p
    simp [Packet.tokens] at ht
    subst_vars
    simp [Reach.calls] at hv
    subst v
    exact .mate _ _ _

def LeftRoots (ss : List Seed) : Prop :=
  ∀ serial v, (serial,v) ∈ ss → ∃ s, forget v = .source false s

theorem Chain.shape {path : List Vertex} (p : Chain g ss path) (roots : LeftRoots ss) :
    Shape (path.map forget) := by
  induction p with
  | seed serial v h =>
    obtain ⟨s,hs⟩ := roots _ _ h
    rw [List.map_singleton, hs]
    exact .pushing .start s
  | high _ e ih => exact ih.extend (high_adj e)
  | low _ e ih => exact ih.extend (low_adj e)
  | cross _ e ih => exact ih.extend (cross_adj e)

theorem terminal_tag {v : Vertex} (h : Reach.Terminal g v) :
    ∃ t, forget v = .target true t := by
  rcases v with u | u <;> cases u with
  | source => contradiction
  | target i j =>
    cases i
    · contradiction
    · exact ⟨j,rfl⟩

theorem Won.triples {stack : Seen} (h : Won g ss stack) (roots : LeftRoots ss) :
    ∃ ps, stack = back ps ∧ ps ≠ [] ∧ Alternating ps false := by
  obtain ⟨v,rest,p,term,rfl⟩ := h
  obtain ⟨t,ht⟩ := terminal_tag term
  have wf := p.shape roots
  rw [List.map_cons, ht] at wf ⊢
  generalize rest.map forget = r at wf ⊢
  cases wf with
  | matched old s =>
    exact ⟨_,rfl,by simp, .append old s t⟩

theorem doubling_exchanges {r n cap : Nat} {events : List Event}
    {h l : Seen} (hr : 0 < r) (roots : LeftRoots ss)
    (ha : quantity false (reference g ss h l) ≤ r)
    (hb : quantity true (reference g ss h l) ≤ n)
    (result : doubling r n g ss h l = some (cap,events))
    (hit : ∃ e ∈ events, cost e = .win) :
    ∃ ps, exchanges events = some ps ∧ ps ≠ [] ∧ ps.length % 2 = 0 ∧
      Alternating ps.reverse false ∧ Won g ss (back ps.reverse) := by
  obtain ⟨stack,hread,hw⟩ := doubling_stack hr ha hb result hit
  obtain ⟨ps,rfl,ne,alt⟩ := hw.triples roots
  refine ⟨ps.reverse, ?_, ?_, ?_, ?_, ?_⟩
  · simp [exchanges, hread, parse_back]
  · simpa using ne
  · simpa using alt.parity
  · simpa using alt
  · simpa using hw

end WMI.Search.Stack


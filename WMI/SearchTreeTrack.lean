import WMI.SearchTreeWidth

/-!
# Descent through a pair of clipped child calls

The mutable call stream is bounded by a *space* envelope only. Along
each branch the active suffix of the implicit column order remains
exactly the corresponding suffix of the original graph. The two
children may have completely different input lengths.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top : ℕ}

def suffixAt (g : Frozen) (i : ℕ) :=
  g.cols.filter (fun x => decide (i≤g.rank x))

structure On (g f : Frozen) : Prop where
  adjacency : f.adj=g.adj
  rank : f.rank=g.rank
  spent : f.spent=g.spent
  tail : suffixAt f f.cut=suffixAt g f.cut

theorem On.next (on : On g f) (inc : f.cut≤k) : On g (Nested.high f k) := by
  refine ⟨on.adjacency,on.rank,on.spent,?_⟩
  change ((suffixAt f f.cut).filter (fun x => decide (k≤f.rank x)))=suffixAt g k
  rw [on.tail,on.rank,suffixAt,List.filter_filter]
  unfold suffixAt
  apply List.filter_congr
  intro x _
  by_cases h : k≤g.rank x
  · simp [h,inc.trans h]
  · simp [h]

theorem On.closed (on : On g f) (closed : Closed g V) : Closed f V := by
  rwa [Closed,on.adjacency]

theorem On.columns (on : On g f) (k : ℕ) :
    (Nested.high f k).dag.columns =
    (suffixAt g f.cut).filter (fun v => decide (g.rank v<k)) := by
  change (suffixAt f f.cut).filter (fun v => decide (f.rank v<k))=_
  rw [on.tail,on.rank]

def escrow (g : Frozen) (V : Seen) := 10*(V.length+g.cols.length)+1

structure Track (g f : Frozen) (V : Seen) (top h U : ℕ) (xs : List Token) : Prop where
  base : On g f
  active : ∀ x∈xs, permitted V f top x
  bound : (xs.length+escrow g V)*2^h≤U

theorem Track.size (pass : Track g f V top h U xs) :
    xs.length+escrow g V≤U := by
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans pass.bound

theorem Track.nodes (pass : Track g f V top h U xs) : ∀ x∈xs, AllIn V x := by
  intro x hx
  have mem := pass.active x hx
  cases x with
  | keep => trivial
  | plain | cross => exact mem.1

theorem Track.limit (pass : Track g f V top h U xs) :
    ∀ x∈xs, Atom.Limited f top x := by
  intro x hx
  have mem := pass.active x hx
  cases x with
  | keep => trivial
  | plain | cross => exact mem.2.2

theorem Track.descend (pass : Track g f V top (h+1) U xs)
    (n : ℕ) (room : n≤2*xs.length+escrow g V) :
    (n+escrow g V)*2^h≤U := by
  have start := pass.bound
  rw [Nat.pow_succ',← Nat.mul_assoc] at start
  exact (Nat.mul_le_mul_right _ (show n+escrow g V≤(xs.length+escrow g V)*2 by omega)).trans start

theorem Track.upper (pass : Track g f V top (h+1) U xs) (inc : f.cut≤k) :
    Track g (Nested.high f k) V top h U (Nested.calls (Nested.high f k) xs) := by
  refine ⟨pass.base.next inc,call_valid pass.nodes ?_,pass.descend _ ?_⟩
  · intro x hx;have mem := pass.limit x hx;cases x <;> exact mem
  · have := calls_bound (Nested.high f k) xs
    unfold escrow;omega

def outHigh (f : Frozen) (k : ℕ) (xs : List Token) (caps : Budget) :=
  Nested.result (Nested.high f k) xs caps

def insertions (f : Frozen) (k : ℕ) (xs : List Token) (caps : Budget) :=
  Nested.crossings f k (outHigh f k xs caps)

theorem Track.sent (pass : Track g f V top h U xs) (closed : Closed g V)
    (k : ℕ) (caps : Budget) :
    (outHigh f k xs caps).length ≤ 4*V.length+xs.length ∧
    ∀ a∈outHigh f k xs caps, Ticket V (Nested.high f k) a :=
  tape (f:=Nested.high f k) (pass.base.closed closed) pass.nodes caps

theorem Track.children (pass : Track g f V top h U xs) (closed : Closed g V)
    (k : ℕ) (caps : Budget) :
    (insertions f k xs caps).length≤4*V.length+xs.length+g.cols.length ∧
    (∀ x∈insertions f k xs caps, AllIn V x) ∧
    (∀ x∈insertions f k xs caps, Atom.Limited f k x) := by
  obtain ⟨limit,all⟩ := pass.sent closed k caps
  have cl : Closed (Nested.high f k) V := pass.base.closed closed
  refine ⟨?_,across cl all [],?_⟩
  · refine (first_space _ _ _ _).trans (Nat.add_le_add limit ?_)
    unfold remaining
    refine (List.length_filter_le _ _).trans ?_
    rw [pass.base.columns]
    exact (List.length_filter_le _ _).trans (List.length_filter_le _ _)
  · have safe : ∀ a∈outHigh f k xs caps, Atom.Legal (Nested.high f k) a := by
      intro a ha
      have ha' := all a ha
      cases a with
      | seed => exact ha'.2
      | frame | row => trivial
    intro x hx
    have := Atom.all_limited (prior:=[]) safe x hx
    cases x <;> exact this

theorem Track.lower (pass : Track g f V top (h+1) U xs)
    (closed : Closed g V) (k : ℕ) (caps : Budget) :
    Track g f V k h U (Nested.calls f (insertions f k xs caps)) := by
  obtain ⟨limit,mem,ok⟩ := pass.children closed k caps
  refine ⟨pass.base,call_valid mem ok,pass.descend _ ?_⟩
  have := calls_bound f (insertions f k xs caps)
  unfold escrow;omega

theorem track_root (g : Frozen) (h : ℕ) (seeds : ∀ x∈ss, Stack.forget x.2∈V)
    (large : ∀ v∈V, g.rank v<top)
    (bound : (2*ss.length+escrow g V)*2^h≤U) :
    Track g (Nested.full g) V top h U (Nested.roots ss) := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,by rwa [roots_length]⟩
  intro x hx
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · trivial
  · exact ⟨seeds _ ha,Nat.zero_le _,large _ (seeds _ ha)⟩

end WMI.Search.Build

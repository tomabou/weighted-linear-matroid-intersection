import WMI.SearchNestedJoin

/-! # Exact recursive composition with cap stops and chronological first hits -/
namespace WMI.Search.Nested
open Cut Recursive RouteRAM
variable {f : Frozen} {k top : ℕ} {g : DAG} {x : Token} {v : Node} {m : Seen}
variable {p q : Skeleton} {xs : List Token} {ys : List Packet} {caps : Budget}

variable {i : Bool} {a : ℕ} {w : Node}
open Atom

theorem compact_exact (valid : ∀ v, Token.cross v ∈ xs → f.cut ≤ f.rank v)
    (prior m : Seen) (old : prior ⊆ m) :
    scan (forest (expand f) (compact prior xs)) m = scan (forest (expand f) xs) m := by
  induction xs generalizing prior m with
  | nil => rfl
  | cons x xs ih =>
    have sub := ih (fun v hv => valid v (List.mem_cons_of_mem _ hv))
    cases x with
    | keep e | plain e =>
      simp only [compact,forest,scan]
      rw [sub prior _ (List.Subset.trans old (scan_mono _ _))]
    | cross v =>
      have left := valid v (List.mem_cons_self ..)
      have act : expand f (.cross v) = highTree f.dag v := by
        rw [expand,mixed,active,ite_eq_left (decide_eq_true left),forestHigh,highCall,
          ite_eq_left left]
      rw [compact]
      split
      · rename_i hv
        have hx : scan (expand f (.cross v)) m = ([],m) := by
          rw [act,highTree.eq_1,scan,ite_eq_left (old hv)]
        rw [sub prior m old,forest,scan.eq_4,hx]
        rfl
      · have marked : v :: m ⊆ (scan (expand f (.cross v)) m).2 := by
          rw [act,highTree.eq_1,scan]
          split
          · rename_i pre
            exact List.cons_subset.mpr ⟨pre,List.Subset.refl _⟩
          · exact scan_mono _ _
        simp only [forest,scan]
        rw [sub _ _ (List.Subset.trans (List.cons_subset_cons v old) marked)]

theorem first_exact (f : Frozen) (k : ℕ) (ys : List Packet) (m : Seen) :
    scan (forest (expand f) (firstRows (high f k).dag.columns f.dag.support [] ys)) m =
      scan (forest (inject f k) ys) m := by
  rw [firstRows_exact _ _ (high f k).dag.distinct _ [] [] (by simp)]
  refine (compact_exact ?_ [] m (List.nil_subset _)).trans
    ((flat_many (series f k) (expand f) ys m).symm)
  intro v hv
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp hv
  cases p with
  | seed | frame => cases List.mem_singleton.mp h
  | row w =>
    obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    cases e
    exact (bounds hu).1

theorem pays (f : Frozen) (k : ℕ) (z : Packet) (hi : z.cost ≠ .idle) (m : Seen) :
    scan (inject f k z) m = ([z],m) := by
  rcases z with (_|_|_|_|_|_)|_|_ <;> first | contradiction | rfl

theorem trimmed (f : Frozen) (k : ℕ) (caps : Budget) (ys : List Packet) (m : Seen) :
    clip Packet.cost caps (scan (forest (inject f k) (clip Packet.cost caps ys)) m).1 =
      clip Packet.cost caps (scan (forest (inject f k) ys) m).1 := by
  induction ys generalizing m caps with
  | nil => rfl
  | cons y ys ih =>
    by_cases idle : y.cost=.idle
    · simp only [clip_cons,idle,debit,stop,Bool.false_eq_true,ite_false,forest,scan]
      exact prepend _ (ih _ _)
    · rw [clip_cons Packet.cost caps y ys]
      by_cases end' : stop caps y.cost=true
      · simp only [end',ite_true,forest,scan,pays f k y idle, List.singleton_append,
          clip_cons]
      · simp only [end',Bool.false_eq_true,ite_false,forest,scan,pays f k y idle,List.singleton_append,clip_cons,ih]

def result (f : Frozen) (xs : List Token) (caps : Budget) :=
  clip Packet.cost caps (scan (forest (forestHigh f) xs) []).1

def crossings (f : Frozen) (k : ℕ) (ys : List Packet) :=
  firstRows (high f k).dag.columns (high f k).dag.support [] ys

theorem step (h : Ordered f) (le : f.cut ≤ k)
    (ok : ∀ x ∈ xs, Fresh x) (caps : Budget) :
    clip Packet.cost caps (scan (forest (expand f)
      (crossings f k (result (high f k) xs caps))) []).1 = result f xs caps := by
  have supp : (high f k).dag.support = f.dag.support := rfl
  rw [crossings,supp,first_exact,result,trimmed,uncompressed h le ok]
  rfl


theorem clean_many {α : Type} (P : α → Skeleton) (ls : List α)
    (h : ∀ a ∈ ls, clean (P a)) : clean (forest P ls) := by
  induction ls with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    exact ⟨a,ih b⟩

theorem clean_high (g : DAG) (v : Node) : clean (highTree g v) := by
  induction v using highTree.induct g with
  | case1 v ih =>
    rw [highTree.eq_1]
    refine ⟨?_,clean_many _ _ (fun w _ => ih w),?_,trivial⟩
    · cases v with
      | source => trivial
      | target i t =>
        rw [opening]
        split
        · exact ⟨trivial,trivial⟩
        · split <;> exact ⟨trivial,trivial,trivial⟩
    · cases v with
      | source => exact ⟨trivial,trivial⟩
      | target i t => rw [Graph.queries];split <;> trivial

theorem family (f : Frozen) : Family (active f.rank f.cut) (forestHigh f) := by
  refine ⟨fun _ => rfl,?_⟩
  intro x act
  cases x with
  | keep => contradiction
  | plain v | cross v =>
    rw [forestHigh,highCall,ite_eq_left (of_decide_eq_true act)]
    exact clear _ (clean_high _ _)

theorem passthrough (f : Frozen) (x : Token) :
    EquivTree (mixed false (active f.rank f.cut) (forestHigh f) x) (forestHigh f x) := by
  intro m
  cases x with
  | keep e => rcases e with _|_|_|_|_|(_|_) <;> rfl
  | plain v | cross v =>
    by_cases ok : f.cut ≤ f.rank v <;>
      simp [mixed,active,ok,forestHigh,highCall,RouteRAM.passive,forest,scan]

def calls (f : Frozen) := pull (active f.rank f.cut) 0

/-- Only newly projected markers enter either child; the parent
results are recovered by a pair of private-stop-sensitive weaves. -/
theorem two_children (h : Ordered f) (le : f.cut ≤ k)
    (ok : ∀ x ∈ xs, Fresh x) (caps : Budget) :
    let g := high f k
    let ys := result g xs caps
    let zs := crossings f k ys
    (∃ a, Weave false 0 xs (result g (calls g xs) caps) a ∧ clip Packet.cost caps a = ys) ∧
    (∃ b, Weave true 0 zs (result f (calls f zs) caps) b ∧ clip Packet.cost caps b = result f xs caps) := by
  intro g ys zs
  constructor
  · obtain ⟨a,r,e⟩ := restore (rows:=false) (i:=0) (xs:=xs) (family g) [] caps
    rw [RouteRAM.scan_eq (fun x m => passthrough g x m)] at e
    exact ⟨_,r,e⟩
  · obtain ⟨a,r,e⟩ := restore (rows:=true) (i:=0) (xs:=zs) (family f) [] caps
    exact ⟨_,r,e.trans (step h le ok caps)⟩

end WMI.Search.Nested

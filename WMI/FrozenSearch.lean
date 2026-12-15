import Std

/-!
# Frozen epoch: chronological cut, private caps, and marker-safe compaction

The two vertex namespaces are represented by separate visited sets. A high
vertex may have an ordered forest of higher children followed by a suffix of
lower calls. Lower vertices cannot call back across a cut. The denotational
reference interpreter runs each lower excursion immediately. The split
interpreter first traverses only the high forest, then processes its stream
of suspended calls with shared low consumption. Both child searches actually
stop at their private bounds; their results are spliced and the combined
budget applied again.

Scripts are finite control trees, not a claimed Word-RAM representation.
They can describe a DAG with sharing (different paths can use the same
vertex name); a guard tests and marks its vertex before visiting children.
-/

namespace WMI.Search

inductive Node
  | source (side : Bool) (label : Nat)
  | target (side : Bool) (label : Nat)
  deriving DecidableEq, Repr

inductive Event
  | marker (serial : Nat)
  | enter (side : Bool) (label : Nat)
  | expose (side : Bool) (label : Nat)
  | reject (side : Bool) (label : Nat)
  | success (label : Nat)
  | ret (v : Node)
  deriving DecidableEq, Repr

/-- Only `cross` calls are removed by compaction. External markers are always
separate `keep` commands, even when the subsequent call tests a seen node. -/
inductive Token
  | keep (e : Event)
  | cross (v : Node)
  | plain (v : Node)
  deriving DecidableEq, Repr

inductive Tree (α : Type)
  | nil
  | emit (a : α)
  | guard (v : Node) (p : Tree α)
  | seq (p q : Tree α)
  deriving Repr

abbrev Plan := Tree Token
abbrev Local := Tree Event
abbrev Seen := List Node
abbrev Low := Node → Local

def scan {α : Type} : Tree α → Seen → List α × Seen
  | .nil, s => ([],s)
  | .emit a, s => ([a],s)
  | .guard v p, s => if v ∈ s then ([],s) else scan p (v :: s)
  | .seq p q, s =>
    let a := scan p s
    let b := scan q a.2
    (a.1 ++ b.1, b.2)

theorem scan_mono {α : Type} (p : Tree α) (s : Seen) : s ⊆ (scan p s).2 := by
  induction p generalizing s with
  | nil | emit => exact List.Subset.refl s
  | guard v p ih =>
    simp only [scan]
    split
    · exact List.Subset.refl s
    · exact List.Subset.trans (List.subset_cons_of_subset v (List.Subset.refl s)) (ih _)
  | seq p q ip iq => exact List.Subset.trans (ip s) (iq _)

/-! Child-local caps include the candidate for the first rejected entry
as an internal stop witness. It is never committed as an entry. -/

abbrev Budget := Bool → Nat
inductive Cost
  | idle
  | win
  | charge (side : Bool)
  deriving DecidableEq, Repr

def cost : Event → Cost
  | .enter i _ => .charge i
  | .success _ => .win
  | _ => .idle

def stop (c : Budget) : Cost → Bool
  | .idle => false
  | .win => true
  | .charge i => c i == 0

def debit (c : Budget) : Cost → Budget
  | .charge i => fun j => if i = j then c j - 1 else c j
  | _ => c

def clipK {α : Type} (view : α → Cost) (c : Budget) :
    List α → (Budget → List α) → List α
  | [], k => k c
  | a :: xs, k =>
    a :: (if stop c (view a) then [] else clipK view (debit c (view a)) xs k)

def clip {α : Type} (view : α → Cost) (c : Budget) (xs : List α) : List α :=
  clipK view c xs (fun _ => [])

@[simp] theorem clip_nil {α : Type} (f : α → Cost) (c : Budget) :
    clip f c [] = [] := rfl

theorem clip_cons {α : Type} (f : α → Cost) (c : Budget) (x : α) (xs : List α) :
    clip f c (x :: xs) =
      x :: (if stop c (f x) then [] else clip f (debit c (f x)) xs) := by
  simp only [clip, clipK]

theorem clipK_append {α : Type} (view : α → Cost) (c : Budget)
    (xs ys : List α) (k : Budget → List α) :
    clipK view c (xs ++ ys) k =
    clipK view c xs (fun c' => clipK view c' ys k) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, clipK]; rw [ih]

private theorem debit_le (c d : Budget) (a b : Cost) (hc : ∀ i, c i ≤ d i)
    (hb : b = .idle ∨ b = a) : ∀ i, debit c a i ≤ debit d b i := by
  intro i
  have hi := hc i
  rcases hb with h | h <;> subst b <;> cases a <;> simp only [debit]
  all_goals first | exact hi | split <;> omega

private theorem stop_le (c d : Budget) (a b : Cost) (hc : ∀ i, c i ≤ d i)
    (hb : b = .idle ∨ b = a) (ha : stop c a ≠ true) : stop d b ≠ true := by
  rcases hb with h | h <;> subst b
  · simp [stop]
  cases a with
  | charge i =>
    have hi := hc i
    simp [stop] at ha ⊢
    omega
  | idle => simp [stop]
  | win => exact ha

/-- If every child charge also occurs in the parent, no omitted child
suffix is needed to decide the parent's first stopping event. -/
theorem clip_absorb {α : Type} (f g : α → Cost)
    (sub : ∀ a, g a = .idle ∨ g a = f a) (c d : Budget)
    (le : ∀ i, c i ≤ d i) (xs : List α) :
    clip f c (clip g d xs) = clip f c xs := by
  induction xs generalizing c d with
  | nil => rfl
  | cons a xs ih =>
    rw [clip_cons, clip_cons, clip_cons]
    by_cases h : stop c (f a) = true
    · rw [ite_eq_left h, ite_eq_left h]
    · have h' := stop_le c d _ _ le (sub a) h
      rw [ite_eq_right h, ite_eq_right h, ite_eq_right h']
      rw [ih _ _ (debit_le c d _ _ le (sub a))]

/-- CPS evaluator; no continuation is run after a private stop. -/
def walk {α β : Type} (map : α → β) (view : β → Cost) :
    Tree α → Seen → Budget → (Seen → Budget → List β) → List β
  | .nil, s, c, k => k s c
  | .emit a, s, c, k =>
    map a :: (if stop c (view (map a)) then [] else k s (debit c (view (map a))))
  | .guard v p, s, c, k => if v ∈ s then k s c else walk map view p (v :: s) c k
  | .seq p q, s, c, k => walk map view p s c (fun t d => walk map view q t d k)

theorem walk_eq {α β : Type} (map : α → β) (view : β → Cost)
    (p : Tree α) (s : Seen) (c : Budget) (k : Seen → Budget → List β) :
    walk map view p s c k =
      clipK view c ((scan p s).1.map map) (k (scan p s).2) := by
  induction p generalizing s c k with
  | nil => rfl
  | emit a => simp only [walk, scan, List.map_cons, List.map_nil, clipK]
  | guard v p ih =>
    simp only [walk, scan]
    split
    · rfl
    · exact ih _ _ _
  | seq p q ip iq =>
    simp only [walk, scan, List.map_append, clipK_append, ip, iq]

/-! High tokens suspended into a shared low computation. -/

inductive Tick
  | high (e : Event)
  | low (e : Event)
  deriving DecidableEq, Repr

def Tick.event : Tick → Event
  | .high e | .low e => e

def total (t : Tick) := cost t.event

def upper : Token → Cost
  | .keep e => cost e
  | _ => .idle

def upperTick : Tick → Cost
  | .high e => cost e
  | .low _ => .idle

def lowerTick : Tick → Cost
  | .low e => cost e
  | .high _ => .idle

def visit (tab : Low) (n : Node) : Local := .guard n (tab n)

def expand (tab : Low) (s : Seen) : Token → List Tick × Seen
  | .keep e => ([.high e], s)
  | .plain n | .cross n =>
    let out := scan (visit tab n) s
    (out.1.map .low, out.2)

theorem expand_mono (tab : Low) (s : Seen) (a : Token) :
    s ⊆ (expand tab s a).2 := by
  cases a with
  | keep => exact List.Subset.refl s
  | plain n | cross n => exact scan_mono (visit tab n) s

theorem expand_cross (tab : Low) (s : Seen) (v : Node) :
    v :: s ⊆ (expand tab s (.cross v)).2 := by
  simp only [expand, visit, scan]
  split
  · rename_i h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · exact h
    · exact h'
  · exact scan_mono _ _

def splice (tab : Low) (s : Seen) : List Token → List Tick × Seen
  | [] => ([],s)
  | a :: xs =>
    let u := expand tab s a
    let w := splice tab u.2 xs
    (u.1 ++ w.1, w.2)

theorem splice_append (tab : Low) (s : Seen) (xs ys : List Token) :
    splice tab s (xs ++ ys) =
      ((splice tab s xs).1 ++ (splice tab (splice tab s xs).2 ys).1,
        (splice tab (splice tab s xs).2 ys).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, splice, ih, List.append_assoc]

/-- The direct interpreter descends into the low region at once. The first
component is the final high visited set; the other two are trace and low set. -/
def direct (tab : Low) : Plan → Seen → Seen → Seen × List Tick × Seen
  | .nil, h, l => (h,[],l)
  | .emit a, h, l => (h, expand tab l a)
  | .guard v p, h, l => if v ∈ h then (h,[],l) else direct tab p (v :: h) l
  | .seq p q, h, l =>
    let a := direct tab p h l
    let b := direct tab q a.1 a.2.2
    (b.1, a.2.1 ++ b.2.1, b.2.2)

/-- The cut lemma. All return events and both final consumption sets,
not just the terminal or path length, agree. -/
theorem split_exact (tab : Low) (p : Plan) (h l : Seen) :
    direct tab p h l = ((scan p h).2, splice tab l (scan p h).1) := by
  induction p generalizing h l with
  | nil => rfl
  | emit a => simp only [direct, scan, splice, List.append_nil]
  | guard v p ih =>
    simp only [direct, scan]
    split
    · rfl
    · exact ih _ _
  | seq p q ip iq =>
    simp only [direct, scan, ip, iq, splice_append]

/-- Actual lower child, including an immediate halt on its own overflow.
The intervening high events are passive boundaries on this pass. -/
def lowerPass (tab : Low) (s : Seen) (c : Budget) : List Token → List Tick
  | [] => []
  | .keep e :: xs => .high e :: lowerPass tab s c xs
  | .cross n :: xs | .plain n :: xs =>
    walk Tick.low lowerTick (visit tab n) s c (fun t d => lowerPass tab t d xs)

theorem lowerPass_eq (tab : Low) (s : Seen) (c : Budget) (xs : List Token) :
    lowerPass tab s c xs = clip lowerTick c (splice tab s xs).1 := by
  unfold clip
  induction xs generalizing s c with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | keep e => exact congrArg (List.cons (.high e)) (ih s c)
    | plain n | cross n =>
      simp only [lowerPass, walk_eq, splice, expand, clipK_append, ih]

theorem upper_passive (c : Budget) (es : List Event) (xs : List Tick) :
    clip upperTick c (es.map Tick.low ++ xs) =
      es.map Tick.low ++ clip upperTick c xs := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact congrArg (List.cons (.low e)) ih

theorem splice_upper (tab : Low) (s : Seen) (c : Budget) (xs : List Token) :
    (splice tab s (clip upper c xs)).1 =
      clip upperTick c (splice tab s xs).1 := by
  induction xs generalizing s c with
  | nil => rfl
  | cons a xs ih =>
    rw [clip_cons]
    cases a with
    | keep e =>
      simp only [splice, expand, List.singleton_append, clip_cons, upper, upperTick]
      by_cases h : stop c (cost e) = true
      · simp [h, splice]
      · simp [h, ih]
    | plain n | cross n =>
      simp only [upper, stop, Bool.false_eq_true, ite_false, debit, splice,
        expand, upper_passive, ih]

/-! Suppressing only repeated newly generated calls. -/

def compact (seen : Seen) : List Token → List Token
  | [] => []
  | .cross v :: xs =>
    if v ∈ seen then compact seen xs else .cross v :: compact (v :: seen) xs
  | .plain v :: xs => .plain v :: compact seen xs
  | .keep e :: xs => .keep e :: compact seen xs

theorem compact_exact (tab : Low) (seen s : Seen) (sub : seen ⊆ s) (xs : List Token) :
    splice tab s (compact seen xs) = splice tab s xs := by
  induction xs generalizing seen s with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | keep e =>
      simp only [compact, splice, expand]
      rw [ih seen s sub]
    | plain v =>
      simp only [compact, splice]
      rw [ih seen _ (List.Subset.trans sub (expand_mono tab s (.plain v)))]
    | cross v =>
      rw [compact]
      split
      · rename_i h
        have hx : expand tab s (.cross v) = ([],s) := by
          simp [expand, visit, scan, sub h]
        rw [ih seen s sub, splice, hx]
        rfl
      · have h := List.Subset.trans (List.cons_subset_cons v sub) (expand_cross tab s v)
        simp only [splice]
        rw [ih (v :: seen) _ h]

def keys : List Token → List Node
  | [] => []
  | .cross n :: xs => n :: keys xs
  | .keep _ :: xs | .plain _ :: xs => keys xs

def boundaries : List Token → List Token
  | [] => []
  | .cross _ :: xs => boundaries xs
  | .keep e :: xs => .keep e :: boundaries xs
  | .plain v :: xs => .plain v :: boundaries xs

/-- Even a consumed external call retains its seed marker, as does every
boundary for the low mate of an already exposed high target. -/
theorem boundaries_compact (seen : Seen) (xs : List Token) :
    boundaries (compact seen xs) = boundaries xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | keep | plain => simp only [compact, boundaries, ih]
    | cross =>
      rw [compact]
      split <;> simp only [boundaries, ih]

theorem keys_compact (v : Node) (seen : Seen) (xs : List Token) :
    v ∈ keys (compact seen xs) ↔ v ∈ keys xs ∧ v ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [compact, keys]
  | cons a xs ih =>
    cases a with
    | keep | plain => simp only [compact, keys, ih]
    | cross w =>
      rw [compact]
      by_cases h : v = w
      · subst v
        split <;> simp_all [keys]
      · split <;> simp [keys, ih, h]

theorem keys_nodup (seen : Seen) (xs : List Token) :
    (keys (compact seen xs)).Nodup := by
  induction xs generalizing seen with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    cases a with
    | keep | plain => exact ih seen
    | cross v =>
      rw [compact]
      split
      · exact ih seen
      · simp only [keys, List.nodup_cons]
        exact ⟨by simp [keys_compact], ih _⟩

theorem generated_bound (targets : List Node) (xs : List Token) (sub : keys xs ⊆ targets) :
    (keys (compact [] xs)).length ≤ targets.length := by
  apply (keys_nodup [] xs).length_le_of_subset
  intro v hv
  exact sub ((keys_compact _ _ _).mp hv).1

/-- The algorithm actually runs the high child under its own cap,
then the low child under an independent full cap. -/
def scheduled (caps : Budget) (p : Plan) (tab : Low) (h l : Seen) : List Tick :=
  let high := walk id upper p h caps (fun _ _ => [])
  let mixed := lowerPass tab l caps (compact [] high)
  clip total caps mixed

theorem scheduled_eq_direct (caps : Budget) (p : Plan) (tab : Low) (h l : Seen) :
    scheduled caps p tab h l = clip total caps (direct tab p h l).2.1 := by
  have lowerSub : ∀ a, lowerTick a = .idle ∨ lowerTick a = total a := by
    intro a; cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have upperSub : ∀ a, upperTick a = .idle ∨ upperTick a = total a := by
    intro a; cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have self : ∀ i, caps i ≤ caps i := fun _ => Nat.le_refl _
  have hh : walk id upper p h caps (fun _ _ => []) = clip upper caps (scan p h).1 := by
    rw [walk_eq, List.map_id]
    rfl
  simp only [scheduled, hh, lowerPass_eq]
  rw [compact_exact _ _ _ (List.nil_subset _),
      clip_absorb _ _ lowerSub _ _ self, splice_upper,
      clip_absorb _ _ upperSub _ _ self, split_exact]

/-! A true first-overflow abort: the offending entry is not replayed;
an earlier terminal excludes every later edit. -/

def commit (caps : Budget) : List Tick → Option (List Event)
  | [] => some []
  | t :: ts =>
    match total t with
    | .win => some [t.event]
    | .idle => (commit caps ts).map (t.event :: ·)
    | .charge i =>
      if caps i == 0 then none
      else (commit (debit caps (.charge i)) ts).map (t.event :: ·)

theorem commit_clip (caps : Budget) (ts : List Tick) :
    commit caps (clip total caps ts) = commit caps ts := by
  induction ts generalizing caps with
  | nil => rfl
  | cons t ts ih =>
    rw [clip_cons, commit, commit]
    cases h : total t with
    | idle => simp [stop, debit, ih]
    | win => rfl
    | charge i =>
      by_cases h' : caps i = 0
      · simp [h']
      · simp [stop, h', ih]

def replay {σ : Type} (edit : σ → Event → σ) (init : σ)
    (accepted : Option (List Event)) : σ :=
  match accepted with
  | none => init
  | some evs => evs.foldl edit init

theorem replay_eq {σ : Type} (edit : σ → Event → σ) (init : σ)
    (caps : Budget) (p : Plan) (tab : Low) (h l : Seen) :
    replay edit init (commit caps (scheduled caps p tab h l)) =
      replay edit init (commit caps (direct tab p h l).2.1) := by
  rw [scheduled_eq_direct, commit_clip]

/-! Return-ordered support rows. An upper child needs only the identity
of a query site, not any of its crossing entries. Each support column is
assigned to the first requesting row in the actual capped chronology. -/

theorem compact_congr (s t : Seen) (h : ∀ v, v ∈ s ↔ v ∈ t)
    (xs : List Token) : compact s xs = compact t xs := by
  induction xs generalizing s t with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | keep e | plain e => simp only [compact, ih s t h]
    | cross v =>
      simp only [compact]
      by_cases hs : v ∈ s
      · rw [ite_eq_left hs, ite_eq_left ((h v).mp hs), ih s t h]
      · have ht : v ∉ t := fun ht => hs ((h v).mpr ht)
        rw [ite_eq_right hs, ite_eq_right ht, ih (v :: s) (v :: t) (by simp [h])]

theorem compact_row (row seen : Seen) (tail : List Token) (nd : row.Nodup) :
    compact seen (row.map Token.cross ++ tail) =
      (row.filter (fun x => decide (x ∉ seen))).map Token.cross ++
        compact (row ++ seen) tail := by
  induction row generalizing seen with
  | nil => rfl
  | cons v row ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.cons_append, compact]
    by_cases hv : v ∈ seen
    · rw [ite_eq_left hv, List.filter_cons_of_neg (by simp [hv]), ih _ nd']
      have eq : ∀ x, x ∈ row ++ seen ↔ x ∈ v :: (row ++ seen) := by
        intro x
        by_cases hx : x = v
        · subst x; simp [hv]
        · simp [hx]
      rw [compact_congr _ _ eq]
    · rw [ite_eq_right hv, List.filter_cons_of_pos (by simp [hv]), ih _ nd']
      have hfilter : row.filter (fun x => decide (x ∉ v :: seen)) =
          row.filter (fun x => decide (x ∉ seen)) := by
        apply List.filter_congr
        intro x hx
        have ne : x ≠ v := by intro he; subst x; contradiction
        simp [ne]
      have eq : ∀ x, x ∈ row ++ (v :: seen) ↔ x ∈ v :: (row ++ seen) := by
        intro x
        simp only [List.mem_append, List.mem_cons]
        grind
      rw [hfilter, compact_congr _ _ eq]
      rfl

inductive Packet
  | frame (e : Event)
  | seed (v : Node)
  | row (src : Node)
  deriving DecidableEq, Repr

abbrev Skeleton := Tree Packet
abbrev Support := Node → Node → Bool

def table (cols : Seen) (support : Support) (src : Node) : Seen :=
  cols.filter (support src)

def Packet.tokens (rows : Node → Seen) : Packet → List Token
  | .frame e => [.keep e]
  | .seed v => [.plain v]
  | .row r => (rows r).map .cross

def Packet.cost : Packet → Cost
  | .frame e => Search.cost e
  | _ => .idle

def firstRows (cols : Seen) (support : Support) (prior : Seen) : List Packet → List Token
  | [] => []
  | .frame e :: xs => .keep e :: firstRows cols support prior xs
  | .seed v :: xs => .plain v :: firstRows cols support prior xs
  | .row r :: xs =>
    let hits := (table cols support r).filter (fun x => !(prior.any (fun j => support j x)))
    hits.map Token.cross ++ firstRows cols support (r :: prior) xs

theorem firstRows_exact (cols : Seen) (support : Support) (nd : cols.Nodup)
    (xs : List Packet) (prior seen : Seen)
    (ok : ∀ x ∈ cols, x ∈ seen ↔ prior.any (fun j => support j x) = true) :
    firstRows cols support prior xs =
      compact seen (xs.flatMap (Packet.tokens (table cols support))) := by
  induction xs generalizing prior seen with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | frame | seed =>
      simp only [firstRows, List.flatMap_cons, Packet.tokens, List.singleton_append,
        compact, ih prior seen ok]
    | row r =>
      have nr : (table cols support r).Nodup := List.filter_sublist.nodup nd
      have hf : (table cols support r).filter (fun x => !(prior.any (fun j => support j x))) =
          (table cols support r).filter (fun x => decide (x ∉ seen)) := by
        apply List.filter_congr
        intro x hx
        have mem := (List.mem_filter.mp hx).1
        rw [Bool.eq_iff_iff]
        simp [ok x mem]
      have hm : ∀ x ∈ cols, x ∈ table cols support r ++ seen ↔
          (r :: prior).any (fun j => support j x) = true := by
        intro x hx
        simp [table, hx, ok x hx]
      simp only [firstRows, List.flatMap_cons, Packet.tokens]
      rw [compact_row _ _ _ nr, hf, ih _ _ hm]

def forest {α β : Type} (f : α → Tree β) : List α → Tree β
  | [] => .nil
  | x :: xs => .seq (f x) (forest f xs)

def materialize (rows : Node → Seen) : Skeleton → Plan
  | .nil => .nil
  | .emit a => forest Tree.emit (a.tokens rows)
  | .guard n p => .guard n (materialize rows p)
  | .seq p q => .seq (materialize rows p) (materialize rows q)

theorem scan_forest {α : Type} (xs : List α) (s : Seen) :
    scan (forest Tree.emit xs) s = (xs, s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [forest, scan, ih, List.singleton_append]

theorem scan_materialize (rows : Node → Seen) (p : Skeleton) (s : Seen) :
    scan (materialize rows p) s =
      ((scan p s).1.flatMap (Packet.tokens rows), (scan p s).2) := by
  induction p generalizing s with
  | nil => rfl
  | emit a => simp [materialize, scan, scan_forest]
  | guard v p ih =>
    simp only [materialize, scan]
    split
    · rfl
    · exact ih _
  | seq p q ip iq =>
    simp only [materialize, scan, ip, iq, List.flatMap_append]

theorem clip_cross (c : Budget) (ns : Seen) (xs : List Token) :
    clip upper c (ns.map Token.cross ++ xs) =
      ns.map Token.cross ++ clip upper c xs := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact congrArg (List.cons (.cross n)) ih

theorem clip_rows (rows : Node → Seen) (c : Budget) (xs : List Packet) :
    clip upper c (xs.flatMap (Packet.tokens rows)) =
      (clip Packet.cost c xs).flatMap (Packet.tokens rows) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | frame e =>
      simp only [List.flatMap_cons, Packet.tokens, List.singleton_append, clip_cons,
        upper, Packet.cost]
      by_cases h : stop c (cost e) = true
      · simp [h]
      · simp [h, ih]
    | seed n => exact congrArg (List.cons (.plain n)) (ih c)
    | row r =>
      simp only [List.flatMap_cons, Packet.tokens, clip_cross, ih, clip_cons, Packet.cost,
        stop, Bool.false_eq_true, ite_false, debit]

def scheduleRows (caps : Budget) (p : Skeleton) (tab : Low)
    (cols : Seen) (support : Support) (h l : Seen) : List Tick :=
  let high := walk id Packet.cost p h caps (fun _ _ => [])
  let packed := firstRows cols support [] high
  clip total caps (lowerPass tab l caps packed)

theorem scheduleRows_exact (caps : Budget) (p : Skeleton) (tab : Low)
    (cols : Seen) (support : Support) (nd : cols.Nodup) (h l : Seen) :
    scheduleRows caps p tab cols support h l =
      clip total caps (direct tab (materialize (table cols support) p) h l).2.1 := by
  rw [← scheduled_eq_direct]
  have high {α : Type} (view : α → Cost) (q : Tree α) :
      walk id view q h caps (fun _ _ => []) = clip view caps (scan q h).1 := by
    rw [walk_eq, List.map_id]
    rfl
  simp only [scheduleRows, scheduled, high, scan_materialize, clip_rows]
  rw [firstRows_exact cols support nd _ [] [] (by simp)]

/-! Instantiation by an ordered, alternating cut DAG. Input rows enumerate
exactly the live unconsumed support at equal signed price in target order.
A mate is always on the opposite side. An absent mate denotes a successful
right singleton or an ineligible left endpoint, not a deleted vertex.
Each order constraint is local to its own interval. -/

structure Graph where
  highRow : Bool → Nat → List Nat
  columns : Seen
  crosses : Bool → Nat → Nat → Bool
  lowRow : Bool → Nat → List Nat
  highMate : Bool → Nat → Option (Nat ⊕ Nat)
  lowMate : Bool → Nat → Option Nat

def Graph.highChildren (g : Graph) : Node → List Node
  | .source i s => (g.highRow i s).map (.target i)
  | .target i t =>
    match g.highMate i t with
    | some (.inl s) => [.source (!i) s]
    | _ => []

def Graph.lowChildren (g : Graph) : Node → List Node
  | .source i s => (g.lowRow i s).map (.target i)
  | .target i t =>
    match g.lowMate i t with
    | some s => [.source (!i) s]
    | none => []

def Graph.support (g : Graph) : Support
  | .source i s, .target j t => (i == j) && g.crosses i s t
  | _, _ => false

def Graph.queries (g : Graph) : Node → List Packet
  | .source i s => [.row (.source i s)]
  | .target i t =>
    match g.highMate i t with
    | some (.inr s) => [.seed (.source (!i) s)]
    | _ => []

def opening (paired : Bool → Nat → Bool) : Node → List Event
  | .source i s => [.enter i s]
  | .target i t =>
    if paired i t then [.expose i t]
    else if i then [.expose i t, .success t]
    else [.expose i t, .reject i t]

structure DAG extends Graph where
  distinct : toGraph.columns.Nodup
  hRank : Node → Nat
  lRank : Node → Nat
  hDecrease : ∀ v w, w ∈ toGraph.highChildren v → hRank w < hRank v
  lDecrease : ∀ v w, w ∈ toGraph.lowChildren v → lRank w < lRank v

def highTree (g : DAG) (v : Node) : Skeleton :=
  .guard v <|
    .seq (forest (fun e => .emit (.frame e))
      (opening (fun i t => (g.highMate i t).isSome) v)) <|
    .seq (forest (fun w : {w // w ∈ g.highChildren v} => highTree g w.val)
        (g.highChildren v).attach) <|
    .seq (forest Tree.emit (g.queries v))
      (.emit (.frame (.ret v)))
termination_by g.hRank v
decreasing_by exact g.hDecrease v _ w.property

def lowBody (g : DAG) (v : Node) : Local :=
  .seq (forest Tree.emit (opening (fun i t => (g.lowMate i t).isSome) v)) <|
  .seq (forest (fun w : {w // w ∈ g.lowChildren v} => .guard w.val (lowBody g w.val))
      (g.lowChildren v).attach)
    (.emit (.ret v))
termination_by g.lRank v
decreasing_by exact g.lDecrease v _ w.property

abbrev Seed := Nat × (Node ⊕ Node)

def seedPlan (g : DAG) (seed : Seed) : Skeleton :=
  .seq (.emit (.frame (.marker seed.1))) <|
    match seed.2 with
    | .inl n => highTree g n
    | .inr n => .emit (.seed n)

def epoch (caps : Budget) (g : DAG) (seeds : List Seed) (h l : Seen) :
    Option (List Event) :=
  commit caps (scheduleRows caps (forest (seedPlan g) seeds) (lowBody g)
    g.columns g.support h l)

/-- Ordinary DFS on all edges, before any child-local pruning. -/
def reference (g : DAG) (seeds : List Seed) (h l : Seen) : List Tick :=
  let p := materialize (table g.columns g.support) (forest (seedPlan g) seeds)
  (direct (lowBody g) p h l).2.1

theorem epoch_exact (caps : Budget) (g : DAG) (seeds : List Seed) (h l : Seen) :
    epoch caps g seeds h l = commit caps (reference g seeds h l) := by
  rw [epoch, scheduleRows_exact _ _ _ _ _ g.distinct, commit_clip]
  rfl

theorem epoch_replay {σ : Type} (edit : σ → Event → σ) (init : σ) (caps : Budget)
    (g : DAG) (seeds : List Seed) (h l : Seen) :
    replay edit init (epoch caps g seeds h l) =
      replay edit init (commit caps (reference g seeds h l)) := by
  rw [epoch_exact]

/-! Normalized doubling and the amortisation interface. Quantities here
count actual first-source entries through the first terminal, not the
longer speculative scripts. -/

def answer : List Tick → List Event
  | [] => []
  | t :: ts => t.event :: (if total t = .win then [] else answer ts)

def quantity (i : Bool) : List Tick → Nat
  | [] => 0
  | t :: ts =>
    match total t with
    | .win => 0
    | .idle => quantity i ts
    | .charge j => if i = j then quantity i ts + 1 else quantity i ts

def fits (c : Budget) (ts : List Tick) : Prop :=
  quantity false ts ≤ c false ∧ quantity true ts ≤ c true

instance (c : Budget) (ts : List Tick) : Decidable (fits c ts) := by
  unfold fits
  infer_instance

theorem commit_formula (c : Budget) (ts : List Tick) :
    commit c ts = if fits c ts then some (answer ts) else none := by
  induction ts generalizing c with
  | nil => simp [commit, fits, quantity, answer]
  | cons t ts ih =>
    rw [commit, answer]
    cases h : total t with
    | win => simp [fits, quantity, h]
    | idle => simp [ih, fits, quantity, h] <;> grind
    | charge i =>
      cases i <;> simp [ih, fits, quantity, h, debit] <;> grind

def normal (r n h : Nat) : Budget := fun i =>
  if i then (n*h + r - 1) / r else h

def capAt (r i : Nat) := min (2^i) r

def retry (r n : Nat) (tryEpoch : Budget → Option (List Event)) (i : Nat) :
    Nat → Option (Nat × List Event)
  | 0 => (tryEpoch (normal r n (capAt r i))).map (capAt r i, ·)
  | f+1 =>
    match tryEpoch (normal r n (capAt r i)) with
    | some result => some (capAt r i, result)
    | none => retry r n tryEpoch (i+1) f

theorem normal_enough {r n : Nat} (hr : 0 < r) (ts : List Tick)
    (hrank : quantity false ts ≤ r) (hsize : quantity true ts ≤ n) :
    fits (normal r n r) ts := by
  refine ⟨hrank, Nat.le_trans hsize ?_⟩
  change n ≤ (n*r + r - 1) / r
  apply (Nat.le_div_iff_mul_le hr).mpr
  omega

theorem normal_fail {r n h : Nat} (hr : 0 < r) (ts : List Tick)
    (bad : ¬fits (normal r n h) ts) :
    h < quantity false ts ∨ n*h < r * quantity true ts := by
  unfold fits at bad
  change ¬ (quantity false ts ≤ h ∧ quantity true ts ≤ (n*h + r - 1)/r) at bad
  by_cases hh : quantity false ts ≤ h
  · have hlt : (n*h + r - 1) / r < quantity true ts := by omega
    have := (Nat.div_lt_iff_lt_mul hr).mp hlt
    rw [Nat.mul_comm r]
    omega
  · exact Or.inl (by omega)

theorem capAt_next (r i : Nat) : capAt r (i+1) = min (2 * capAt r i) r := by
  unfold capAt
  rw [Nat.pow_succ]
  omega

private theorem retry_exact {r n : Nat} (hr : 0 < r)
    (ts : List Tick) (hrank : quantity false ts ≤ r) (hsize : quantity true ts ≤ n)
    (tryEpoch : Budget → Option (List Event))
    (spec : ∀ c, tryEpoch c = commit c ts)
    (i f : Nat) (cover : r ≤ 2^(i+f)) :
    ∃ h, retry r n tryEpoch i f = some (h, answer ts) ∧ fits (normal r n h) ts ∧
      (h = capAt r i ∨ ∃ b, h = min (2*b) r ∧
        (b < quantity false ts ∨ n*b < r * quantity true ts)) := by
  induction f generalizing i with
  | zero =>
    have hh : capAt r i = r := Nat.min_eq_right cover
    have ok := normal_enough hr ts hrank hsize
    refine ⟨r, ?_, ok, Or.inl hh.symm⟩
    simp [retry, hh, spec, commit_formula, ok]
  | succ f ih =>
    rw [retry, spec, commit_formula]
    by_cases hf : fits (normal r n (capAt r i)) ts
    · rw [ite_eq_left hf]
      exact ⟨capAt r i, rfl, hf, Or.inl rfl⟩
    · rw [ite_eq_right hf]
      have cover' : r ≤ 2^(i+1+f) := by
        rw [show i+1+f = i+(f+1) by omega]
        exact cover
      obtain ⟨h, ha, hb, hc⟩ := ih (i+1) cover'
      refine ⟨h, ha, hb, Or.inr ?_⟩
      rcases hc with he | he
      · exact ⟨capAt r i, he.trans (capAt_next r i), normal_fail hr ts hf⟩
      · exact he

def doubling (r n : Nat) (g : DAG) (seeds : List Seed) (hs ls : Seen) :=
  retry r n (fun c => epoch c g seeds hs ls) 0 (r.log2+1)

/-- The last conjunct is definitionally `WMI.Cost.LastCap`. The final
cap never fails if the numbers of eligible source slots are respected. -/
theorem certified_doubling {r n : Nat} (hr : 0 < r)
    (g : DAG) (seeds : List Seed) (hs ls : Seen)
    (hrank : quantity false (reference g seeds hs ls) ≤ r)
    (hsize : quantity true (reference g seeds hs ls) ≤ n) :
    ∃ h, doubling r n g seeds hs ls = some (h, answer (reference g seeds hs ls)) ∧
      fits (normal r n h) (reference g seeds hs ls) ∧
      (h = 1 ∨ ∃ b, h = min (2*b) r ∧
        (b < quantity false (reference g seeds hs ls) ∨
          n*b < r * quantity true (reference g seeds hs ls))) := by
  have hc : r ≤ 2^(0+(r.log2+1)) := by
    rw [Nat.zero_add]
    exact Nat.le_of_lt Nat.lt_log2_self
  have hh : capAt r 0 = 1 := by exact Nat.min_eq_left hr
  have h := retry_exact hr _ hrank hsize
    (fun c => epoch c g seeds hs ls) (fun c => epoch_exact c g seeds hs ls) 0 _ hc
  rw [hh] at h
  exact h

private theorem retry_index {r n : Nat} {tryEpoch : Budget → Option (List Event)}
    {i f h : Nat} {result : List Event}
    (done : retry r n tryEpoch i f = some (h, result)) :
    ∃ t, i ≤ t ∧ t ≤ i+f ∧ h = capAt r t ∧
      tryEpoch (normal r n h) = some result ∧
      ∀ j, i ≤ j → j < t → tryEpoch (normal r n (capAt r j)) = none := by
  induction f generalizing i with
  | zero =>
    rw [retry] at done
    cases he : tryEpoch (normal r n (capAt r i)) with
    | none => rw [he] at done; contradiction
    | some evs =>
      rw [he] at done
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      exact ⟨i, Nat.le_refl _, Nat.le_refl _, rfl, he, by intros; omega⟩
  | succ f ih =>
    rw [retry] at done
    cases he : tryEpoch (normal r n (capAt r i)) with
    | some evs =>
      rw [he] at done
      simp only [Option.some.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      exact ⟨i, Nat.le_refl _, by omega, rfl, he, by intros; omega⟩
    | none =>
      rw [he] at done
      obtain ⟨t, ha, hb, hh, ht, prev⟩ := ih done
      refine ⟨t, by omega, by omega, hh, ht, ?_⟩
      intro j hj hjt
      by_cases e : j = i
      · subst j; exact he
      · exact prev j (by omega) hjt

/-- Supplies the exact predecessor condition used by the geometric
work bound. No earlier trial at the final clipped rank can have failed. -/
theorem doubling_index {r n : Nat} (hr : 0 < r)
    (g : DAG) (seeds : List Seed) (hs ls : Seen)
    (hrank : quantity false (reference g seeds hs ls) ≤ r)
    (hsize : quantity true (reference g seeds hs ls) ≤ n)
    {h : Nat} {result : List Event}
    (done : doubling r n g seeds hs ls = some (h, result)) :
    ∃ t, t ≤ r.log2+1 ∧ h = capAt r t ∧ (∀ j < t, 2^j < r) ∧
      epoch (normal r n h) g seeds hs ls = some result := by
  unfold doubling at done
  obtain ⟨t, _, hb, hh, ht, prev⟩ := retry_index done
  refine ⟨t, by omega, hh, ?_, ht⟩
  intro j hj
  by_cases hcap : r ≤ 2^j
  · have hp := prev j (Nat.zero_le _) hj
    have hfull : capAt r j = r := Nat.min_eq_right hcap
    rw [hfull, epoch_exact, commit_formula, ite_eq_left (normal_enough hr _ hrank hsize)] at hp
    contradiction
  · omega

/-! Regression: two high sources both want target 5. The nested
source 4, not the earlier entry 0, owns it. -/

namespace Example

private def g : Graph where
  highRow i s := if !i && s == 0 then [1] else if i && s == 2 then [3] else []
  lowRow i s := if i && s == 6 then [7] else []
  columns := [.target false 5]
  crosses i s t := !i && (s == 0 || s == 4) && t == 5
  highMate i t := if !i && t == 1 then some (.inl 2)
    else if i && t == 3 then some (.inl 4) else none
  lowMate i t := if !i && t == 5 then some 6 else none

private def rank : Node → Nat
 | .source _ i | .target _ i => 8 - i

private def dag : DAG where
  toGraph := g
  distinct := by simp [g]
  hRank := rank
  lRank := rank
  hDecrease := by
    intro v w h
    cases v <;> simp [Graph.highChildren, g] at h <;> grind [rank]
  lDecrease := by
    intro v w h
    cases v <;> simp [Graph.lowChildren, g] at h <;> grind [rank]

private def seed : Seed := (91, .inl (.source false 0))

example : epoch (fun _ => 2) dag [seed] [] [] = some [
    .marker 91, .enter false 0, .expose false 1, .enter true 2, .expose true 3,
    .enter false 4, .expose false 5, .enter true 6, .expose true 7, .success 7] := by
  decide +kernel

example : epoch (fun _ => 1) dag [seed] [] [] = none := by
  decide +kernel

example : epoch (fun _ => 0) dag
    [(10, .inr (.target false 5)), (11, .inr (.target false 5))]
    [] [.target false 5] = some [.marker 10, .marker 11] := by
  decide +kernel

end Example

end WMI.Search

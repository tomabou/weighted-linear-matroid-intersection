import WMI.SearchMask
import WMI.SearchBound

/-!
# Arbitrarily deep chronological refinement

A guard is a visit to one frozen slot. Its body contains its ordered
children, its edits and its return. Inherited markers are emissions
outside guards. A decomposition is any binary tree of topological cuts;
it need not be balanced for correctness. This file proves recursive
capping and compaction, not the memory size of a particular representation.
-/
namespace WMI.Search.Recursive

variable {α β : Type}

abbrev Cut := Node → Bool

inductive Layout where
  | atom
  | split (cut : Cut) (upper lower : Layout)

def Layout.tests : Layout → List Cut
  | .atom => []
  | .split q u l => q :: u.tests ++ l.tests

/-- No guard in this script enters the upper half. -/
def Below (q : Cut) : Tree α → Prop
  | .nil | .emit _ => True
  | .guard v p => q v = false ∧ Below q p
  | .seq p r => Below q p ∧ Below q r

/-- A lower visit cannot have any upper descendant. -/
def Ordered (q : Cut) : Tree α → Prop
  | .nil | .emit _ => True
  | .guard v p => (q v = false → Below q p) ∧ Ordered q p
  | .seq p r => Ordered q p ∧ Ordered q r

def Valid (d : Layout) (p : Tree α) := ∀ q ∈ d.tests, Ordered q p

inductive Parcel (α : Type)
  | frame (a : α)
  | defer (v : Node) (body : Tree α)

def project (q : Cut) : Tree α → Tree (Parcel α)
  | .nil => .nil
  | .emit a => .emit (.frame a)
  | .guard v p =>
    if q v then .guard v (project q p) else .emit (.defer v p)
  | .seq p r => .seq (project q p) (project q r)

def paint (f : α → β) : Tree α → Tree β
  | .nil => .nil
  | .emit a => .emit (f a)
  | .guard v p => .guard v (paint f p)
  | .seq p r => .seq (paint f p) (paint f r)

def unfoldOne : Parcel α → Tree (Bool × α)
  | .frame a => .emit (true, a)
  | .defer v p => .guard v (paint (false, ·) p)

abbrev thread (xs : List (Parcel α)) := forest unfoldOne xs

def preserve (q : Cut) (h l s : Seen) : Prop :=
  (∀ v, q v = true → (v ∈ h ↔ v ∈ s)) ∧
  (∀ v, q v = false → (v ∈ l ↔ v ∈ s))

theorem preserve.upper {q : Cut} {h l s : Seen} (ok : preserve q h l s)
    (v : Node) (hv : q v = true) :
    preserve q (v :: h) l (v :: s) := by
  constructor
  · intro w hw; simp [ok.1 w hw]
  · intro w hw
    have ne : w ≠ v := by intro e; subst w; simp [hv] at hw
    simp [ok.2 w hw, ne]

theorem preserve.lower {q : Cut} {h l s : Seen} (ok : preserve q h l s)
    (v : Node) (hv : q v = false) :
    preserve q h (v :: l) (v :: s) := by
  constructor
  · intro w hw
    have ne : w ≠ v := by intro e; subst w; simp [hv] at hw
    simp [ok.1 w hw, ne]
  · intro w hw; simp [ok.2 w hw]

theorem scan_paint (f : α → β) (p : Tree α) (s : Seen) :
    scan (paint f p) s = ((scan p s).1.map f, (scan p s).2) := by
  induction p generalizing s with
  | nil | emit => rfl
  | guard v p ip =>
    simp only [paint, scan]
    split
    · rfl
    · exact ip _
  | seq p r ip ir => simp only [paint, scan, ip, ir, List.map_append]

theorem through_lower {q : Cut} (p : Tree α) (low : Below q p)
    (h l s : Seen) (ok : preserve q h l s) :
    (scan p l).1 = (scan p s).1 ∧ preserve q h (scan p l).2 (scan p s).2 := by
  induction p generalizing l s with
  | nil | emit => exact ⟨rfl, ok⟩
  | guard v p ip =>
    rw [Below] at low
    simp only [scan]
    by_cases hs : v ∈ s
    · rw [ite_eq_left hs, ite_eq_left ((ok.2 v low.1).mpr hs)]
      exact ⟨rfl, ok⟩
    · rw [ite_eq_right hs, ite_eq_right (mt (ok.2 v low.1).mp hs)]
      exact ip low.2 _ _ (ok.lower v low.1)
  | seq p r ip ir =>
    rw [Below] at low
    have a := ip low.1 l s ok
    have b := ir low.2 _ _ a.2
    simp only [scan, a.1, b.1, b.2, and_self]

theorem thread_append (xs ys : List (Parcel α)) (l : Seen) :
    scan (thread (xs ++ ys)) l =
      ((scan (thread xs) l).1 ++
       (scan (thread ys) (scan (thread xs) l).2).1,
       (scan (thread ys) (scan (thread xs) l).2).2) := by
  unfold thread
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, forest, scan, ih, List.append_assoc]

theorem split (q : Cut) (p : Tree α) (ord : Ordered q p)
    (h l s : Seen) (ok : preserve q h l s) :
    let u := scan (project q p) h
    let v := scan (thread u.1) l
    v.1.map Prod.snd = (scan p s).1 ∧ preserve q u.2 v.2 (scan p s).2 := by
  induction p generalizing h l s with
  | nil | emit => exact ⟨rfl, ok⟩
  | guard v p ip =>
    rw [Ordered] at ord
    by_cases hv : q v = true
    · simp only [project, hv, ite_true, scan]
      by_cases hs : v ∈ s
      · rw [ite_eq_left hs, ite_eq_left ((ok.1 _ hv).mpr hs)]
        exact ⟨rfl, ok⟩
      · rw [ite_eq_right hs, ite_eq_right (mt (ok.1 _ hv).mp hs)]
        exact ip ord.2 _ _ _ (ok.upper v hv)
    · have hq : q v = false := by simp [hv]
      have low : Below q (.guard v p) := ⟨hq, ord.1 hq⟩
      have hx := through_lower (.guard v p) low h l s ok
      have hp : scan (thread [.defer v p]) l =
          (((scan (.guard v p) l).1.map (false, ·)), (scan (.guard v p) l).2) := by
        change scan (.seq (paint (false, ·) (.guard v p)) .nil) l = _
        rw [scan.eq_4, scan_paint]
        simp [scan]
      simp only [project, hq, Bool.false_eq_true, ite_false]
      change ((scan (thread [.defer v p]) l).1.map Prod.snd = _) ∧
        preserve q h (scan (thread [.defer v p]) l).2 _
      rw [hp]
      refine ⟨?_, hx.2⟩
      simpa [List.map_map, Function.comp_def] using hx.1
  | seq p r ip ir =>
    rw [Ordered] at ord
    have a := ip ord.1 h l s ok
    have b := ir ord.2 _ _ _ a.2
    simp only [project, scan, thread_append, List.map_append, a.1, b.1]
    exact ⟨trivial, b.2⟩

theorem project_below (q r : Cut) (p : Tree α) (h : Below r p) :
    Below r (project q p) := by
  induction p with
  | nil | emit => trivial
  | guard v p ip =>
    rw [Below] at h
    rw [project]
    split
    · exact ⟨h.1, ip h.2⟩
    · trivial
  | seq p t ip it => exact ⟨ip h.1, it h.2⟩

theorem project_ordered (q r : Cut) (p : Tree α) (h : Ordered r p) :
    Ordered r (project q p) := by
  induction p with
  | nil | emit => trivial
  | guard v p ip =>
    rw [Ordered] at h
    rw [project]
    split
    · exact ⟨fun hv => project_below _ _ _ (h.1 hv), ip h.2⟩
    · trivial
  | seq p t ip it => exact ⟨ip h.1, it h.2⟩

theorem paint_below (f : α → β) (r : Cut) (p : Tree α) (h : Below r p) :
    Below r (paint f p) := by
  induction p with
  | nil | emit => trivial
  | guard v p ip => exact ⟨h.1, ip h.2⟩
  | seq p t ip it => exact ⟨ip h.1, it h.2⟩

theorem paint_ordered (f : α → β) (r : Cut) (p : Tree α) (h : Ordered r p) :
    Ordered r (paint f p) := by
  induction p with
  | nil | emit => trivial
  | guard v p ip => exact ⟨fun hv => paint_below _ _ _ (h.1 hv), ip h.2⟩
  | seq p t ip it => exact ⟨ip h.1, it h.2⟩

theorem pending_ordered (q r : Cut) (p : Tree α) (h : Ordered r p) (s : Seen) :
    ∀ a ∈ (scan (project q p) s).1, Ordered r (unfoldOne a) := by
  induction p generalizing s with
  | nil => simp [project, scan]
  | emit a => simp [project, scan, unfoldOne, Ordered]
  | guard v p ip =>
    rw [project]
    split
    · rw [scan]
      split
      · simp
      · exact ip h.2 _
    · intro a ha
      simp only [scan, List.mem_singleton] at ha
      subst a
      exact paint_ordered (false, ·) r (.guard v p) h
  | seq p t ip it =>
    intro a ha
    simp only [project, scan, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ip h.1 s a ha
    · exact it h.2 _ a ha

theorem thread_ordered (r : Cut) (as : List (Parcel α))
    (h : ∀ a ∈ as, Ordered r (unfoldOne a)) : Ordered r (thread as) := by
  unfold thread
  induction as with
  | nil => trivial
  | cons a as ih =>
    rw [List.forall_mem_cons] at h
    exact ⟨h.1, ih h.2⟩

/-- Deferred *tests* can be compacted because all ordinary emissions,
including markers, remain in the stream independently. -/
def prune (u : Seen) : List (Parcel α) → List (Parcel α)
  | [] => []
  | .frame a :: xs => .frame a :: prune u xs
  | .defer v p :: xs =>
    if v ∈ u then prune u xs else .defer v p :: prune (v :: u) xs

theorem prune_sub (u : Seen) (xs : List (Parcel α)) : (prune u xs).Sublist xs := by
  induction xs generalizing u with
  | nil => exact .refl _
  | cons a xs ih =>
    cases a with
    | frame => exact .cons_cons _ (ih _)
    | defer v p =>
      rw [prune]
      split
      · exact .cons _ (ih _)
      · exact .cons_cons _ (ih _)

theorem prune_exact (xs : List (Parcel α)) (u s : Seen) (hu : u ⊆ s) :
    scan (thread (prune u xs)) s = scan (thread xs) s := by
  unfold thread
  induction xs generalizing u s with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | frame =>
      simp only [prune, forest, unfoldOne, scan]
      rw [ih u s hu]
    | defer v p =>
      rw [prune]
      split
      · rename_i h
        simp [forest, unfoldOne, scan, hu h, ih u s hu]
      · simp only [forest, unfoldOne, scan]
        have hsub : v :: u ⊆
            (if v ∈ s then ([],s) else scan (paint (false, ·) p) (v :: s)).2 := by
          split
          · rename_i h
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact h
            · exact hu hx
          · exact (List.cons_subset_cons v hu).trans (scan_mono _ _)
        rw [ih (v::u) _ hsub]

theorem clip_sublist (f : α → Cost) (c : Budget) (xs : List α) :
    (clip f c xs).Sublist xs := by
  induction xs generalizing c with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [clip_cons]
    split
    · exact .cons_cons _ (List.nil_sublist _)
    · exact .cons_cons _ (ih _)

def toll (view : α → Cost) : Parcel α → Cost
  | .frame a => view a
  | .defer _ _ => .idle

def child (i : Bool) (view : α → Cost) (x : Bool × α) : Cost :=
  if x.1 = i then view x.2 else .idle

def combined (view : α → Cost) (x : Bool × α) := view x.2

theorem child_le (i : Bool) (view : α → Cost) (x : Bool × α) :
    child i view x = .idle ∨ child i view x = combined view x := by
  unfold child
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem passive (view : α → Cost) (c : Budget) (es : List α) (xs : List (Bool × α)) :
    clip (child true view) c (es.map (false, ·) ++ xs) =
      es.map (false, ·) ++ clip (child true view) c xs := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons (false,e)) ih

theorem defer_scan (v : Node) (p : Tree α) (xs : List (Parcel α)) (s : Seen) :
    (scan (thread (.defer v p :: xs)) s).1 =
      (scan (.guard v p) s).1.map (false, ·) ++
        (scan (thread xs) (scan (.guard v p) s).2).1 := by
  change (scan (.seq (paint (false, ·) (.guard v p)) (thread xs)) s).1 = _
  rw [scan.eq_4, scan_paint]

theorem commute (view : α → Cost) (c : Budget) (xs : List (Parcel α)) (s : Seen) :
    (scan (thread (clip (toll view) c xs)) s).1 =
      clip (child true view) c (scan (thread xs) s).1 := by
  induction xs generalizing s c with
  | nil => rfl
  | cons a xs ih =>
    rw [clip_cons]
    cases a with
    | frame e =>
      change (true,e) :: (scan (thread (if stop c (view e) then []
        else clip (toll view) (debit c (view e)) xs)) s).1 =
        clip (child true view) c ((true,e) :: (scan (thread xs) s).1)
      rw [clip_cons]
      by_cases h : stop c (view e) = true
      · simp [child, h, thread, forest, scan]
      · simp [child, h, ih]
    | defer v p =>
      simp only [toll, stop, Bool.false_eq_true, ite_false, debit,
        defer_scan, passive, ih]

theorem clip_map (view : α → Cost) (c : Budget) (xs : List (Bool × α)) :
    (clip (combined view) c xs).map Prod.snd = clip view c (xs.map Prod.snd) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    rw [clip_cons, List.map_cons, List.map_cons, clip_cons]
    by_cases h : stop c (view a.2) = true <;> simp [combined, h, ih]

/-- One recursive call per child. All markers survive; only suspended
low tests with repeated slot identity disappear from the second input. -/
def run : Layout → {α : Type} → (α → Cost) → Tree α → Seen → Budget → List α
  | .atom, _, view, p, s, c => walk id view p s c (fun _ _ => [])
  | .split q u l, _, view, p, s, c =>
    let stream := run u (toll view) (project q p) s c
    let lower := run l (child false view) (thread (prune [] stream)) s c
    (clip (combined view) c lower).map Prod.snd

theorem run_exact (d : Layout) (view : α → Cost) (p : Tree α) (s : Seen)
    (c : Budget) (valid : Valid d p) :
    run d view p s c = clip view c (scan p s).1 := by
  induction d generalizing α with
  | atom =>
    rw [run, walk_eq, List.map_id]
    rfl
  | split q u l iu il =>
    have top : Ordered q p := valid q (by simp [Layout.tests])
    have vu : Valid u (project q p) := by
      intro r hr
      exact project_ordered q r p (valid r (by simp [Layout.tests, hr]))
    let xs := (scan (project q p) s).1
    let raw := clip (toll view) c xs
    have vl : Valid l (thread (prune [] raw)) := by
      intro r hr
      have sub : prune [] raw ⊆ xs :=
        (prune_sub _ _).subset.trans (clip_sublist _ _ _).subset
      apply thread_ordered
      intro a ha
      exact pending_ordered q r p (valid r (by simp [Layout.tests, hr])) s a (sub ha)
    have all := split q p top s s s ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
    have le : ∀ i, c i ≤ c i := fun _ => Nat.le_refl _
    simp only [run, iu _ _ vu]
    rw [il _ _ vl, prune_exact _ _ _ (List.nil_subset _),
      clip_absorb _ _ (child_le false view) c c le, commute,
      clip_absorb _ _ (child_le true view) c c le, clip_map, all.1]


/-! A hierarchy of monotone cuts on each side of the typed graph. -/

inductive Splits
  | leaf
  | node (threshold : Nat) (u l : Splits)

def Splits.layout (rank : Node → Nat) : Splits → Layout
  | .leaf => .atom
  | .node t u l => .split (fun v => decide (t ≤ rank v))
      (u.layout rank) (l.layout rank)

theorem Splits.descend (rank : Node → Nat) (d : Splits)
    (q : Cut) (hq : q ∈ (d.layout rank).tests)
    (v w : Node) (h : rank w < rank v) (hv : q v = false) : q w = false := by
  induction d with
  | leaf => simp [Splits.layout, Layout.tests] at hq
  | node t u l iu il =>
    simp only [Splits.layout, Layout.tests, List.mem_append, List.mem_cons] at hq
    rcases hq with (he | hq) | hq
    · subst q; simp only [decide_eq_false_iff_not] at hv ⊢; omega
    · exact iu hq
    · exact il hq

private def ValidAt (q : Cut) (v : Node) (p : Tree α) :=
  Ordered q p ∧ (q v = false → Below q p)

private theorem valid_seq {q : Cut} {v : Node} {p t : Tree α}
    (hp : ValidAt q v p) (ht : ValidAt q v t) :
    ValidAt q v (.seq p t) := ⟨⟨hp.1, ht.1⟩, fun hv => ⟨hp.2 hv, ht.2 hv⟩⟩

private theorem valid_guard {q : Cut} {v : Node} {p : Tree α}
    (hp : ValidAt q v p) : ValidAt q v (.guard v p) :=
  ⟨⟨hp.2, hp.1⟩, fun hv => ⟨hv, hp.2 hv⟩⟩

private theorem valid_emit {q : Cut} {v : Node} {a : α} :
    ValidAt q v (.emit a) := ⟨trivial, fun _ => trivial⟩

private theorem valid_forest {q : Cut} {v : Node} (f : α → Tree β) (ls : List α)
    (h : ∀ a, ValidAt q v (f a)) : ValidAt q v (forest f ls) := by
  induction ls with
  | nil => exact ⟨trivial, fun _ => trivial⟩
  | cons a ls ih => exact valid_seq (h a) ih

private theorem high_order (g : DAG) (d : Splits) (q : Cut)
    (hq : q ∈ (d.layout g.hRank).tests) (v : Node) :
    ValidAt q v (highTree g v) := by
  induction v using highTree.induct g with
  | case1 v ih =>
    rw [highTree.eq_1]
    apply valid_guard
    apply valid_seq (valid_forest _ _ (fun _ => valid_emit))
    refine valid_seq ?_ (valid_seq (valid_forest _ _ (fun _ => valid_emit)) valid_emit)
    apply valid_forest
    intro w
    exact ⟨(ih w).1, fun hv =>
      (ih w).2 (d.descend _ _ hq v w.val (g.hDecrease _ _ w.property) hv)⟩

private theorem low_order (g : DAG) (d : Splits) (q : Cut)
    (hq : q ∈ (d.layout g.lRank).tests) (v : Node) :
    ValidAt q v (visit (lowBody g) v) := by
  induction v using lowBody.induct g with
  | case1 v ih =>
    rw [visit, lowBody.eq_1]
    apply valid_guard
    apply valid_seq (valid_forest _ _ (fun _ => valid_emit))
    refine valid_seq ?_ valid_emit
    apply valid_forest
    intro w
    exact ⟨(ih w).1, fun hv =>
      (ih w).2 (d.descend _ _ hq v w.val (g.lDecrease _ _ w.property) hv)⟩

private theorem ordered_forest {q : Cut} (f : α → Tree β) (ls : List α)
    (h : ∀ a, Ordered q (f a)) : Ordered q (forest f ls) := by
  induction ls with
  | nil => trivial
  | cons a ls ih => exact ⟨h a, ih⟩

theorem high_valid (g : DAG) (d : Splits) (seeds : List Seed) :
    Valid (d.layout g.hRank) (forest (seedPlan g) seeds) := by
  intro q hq
  apply ordered_forest
  intro seed
  rw [seedPlan, Ordered]
  refine ⟨trivial, ?_⟩
  split
  · exact (high_order g d q hq _).1
  · trivial

def expandTree (tab : Low) : Token → Tree Tick
  | .keep e => .emit (.high e)
  | .plain v | .cross v => paint Tick.low (visit tab v)

theorem low_valid (g : DAG) (d : Splits) (xs : List Token) :
    Valid (d.layout g.lRank) (forest (expandTree (lowBody g)) xs) := by
  intro q hq
  apply ordered_forest
  intro a
  cases a with
  | keep => trivial
  | plain v | cross v => exact paint_ordered _ _ _ (low_order g d q hq v).1

theorem expandTree_eq (tab : Low) (xs : List Token) (s : Seen) :
    scan (forest (expandTree tab) xs) s = splice tab s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have h : scan (expandTree tab a) s = expand tab s a := by
      cases a with
      | keep => rfl
      | plain v | cross v => exact scan_paint Tick.low (visit tab v) s
    rw [forest, scan.eq_4, h, ih, splice]

def firstPhase (g : DAG) (d : Splits) (seeds : List Seed) (h : Seen) (c : Budget) :=
  run (d.layout g.hRank) Packet.cost (forest (seedPlan g) seeds) h c

def secondPhase (g : DAG) (d : Splits) (xs : List Token) (l : Seen) (c : Budget) :=
  run (d.layout g.lRank) lowerTick (forest (expandTree (lowBody g)) xs) l c

theorem first_eq (g : DAG) (d : Splits) (seeds : List Seed) (h : Seen) (c : Budget) :
    firstPhase g d seeds h c =
      walk id Packet.cost (forest (seedPlan g) seeds) h c (fun _ _ => []) := by
  rw [firstPhase, run_exact _ _ _ _ _ (high_valid g d seeds), walk_eq, List.map_id]
  rfl

theorem second_eq (g : DAG) (d : Splits) (xs : List Token) (l : Seen) (c : Budget) :
    secondPhase g d xs l c = lowerPass (lowBody g) l c xs := by
  rw [secondPhase, run_exact _ _ _ _ _ (low_valid g d xs), expandTree_eq, lowerPass_eq]

def recursiveEpoch (u l : Splits) (caps : Budget) (g : DAG) (seeds : List Seed)
    (hs ls : Seen) : Option (List Event) :=
  let hi := firstPhase g u seeds hs caps
  let streams := firstRows g.columns g.support [] hi
  let lo := secondPhase g l streams ls caps
  commit caps (clip total caps lo)

theorem recursive_eq (u l : Splits) (caps : Budget) (g : DAG) (seeds : List Seed)
    (hs ls : Seen) : recursiveEpoch u l caps g seeds hs ls = epoch caps g seeds hs ls := by
  simp only [recursiveEpoch, first_eq, second_eq, epoch, scheduleRows]

theorem recursive_exact (u l : Splits) (caps : Budget) (g : DAG) (seeds : List Seed)
    (hs ls : Seen) :
    recursiveEpoch u l caps g seeds hs ls = commit caps (reference g seeds hs ls) := by
  rw [recursive_eq, epoch_exact]


def recursiveDoubling (u l : Splits) (r n : Nat) (g : DAG) (seeds : List Seed)
    (hs ls : Seen) : Option (Nat × List Event) :=
  retry r n (fun c => recursiveEpoch u l c g seeds hs ls) 0 (r.log2+1)

theorem recursive_doubling_eq (u l : Splits) (r n : Nat) (g : DAG) (seeds : List Seed)
    (hs ls : Seen) : recursiveDoubling u l r n g seeds hs ls = doubling r n g seeds hs ls := by
  simp only [recursiveDoubling, doubling, recursive_eq]

theorem recursive_doubling {r n : Nat} (u l : Splits) (hr : 0 < r)
    {g : DAG} {seeds : List Seed}
    (H : Supply g seeds false) (L : Supply g seeds true) (hs ls : Seen)
    (ha : H.high.length + H.low.length ≤ r)
    (hb : L.high.length + L.low.length ≤ n) :
    ∃ h, recursiveDoubling u l r n g seeds hs ls =
           some (h, answer (reference g seeds hs ls)) ∧
      fits (normal r n h) (reference g seeds hs ls) ∧
      (h = 1 ∨ ∃ b, h = min (2*b) r ∧
        (b < quantity false (reference g seeds hs ls) ∨
          n*b < r * quantity true (reference g seeds hs ls))) := by
  rw [recursive_doubling_eq]
  exact inventory_doubling hr H L hs ls ha hb

theorem recursive_budget (u : Splits) (g : DAG) (seeds : List Seed) (hs : Seen)
    (c : Budget) (i : Bool) :
    (firstPhase g u seeds hs c).countP (rowSide i) ≤ c i := by
  rw [first_eq]
  exact query_budget _ _ _ _ _

/-- The mask kernel operates on an arbitrary number of packed target
stripes. Input preparation and the recursive children are not included
in its instruction count. -/
theorem recursive_mask {b : Nat} (u l : Splits) (g : DAG) (seeds : List Seed)
    (hs ls : Seen) (caps : Budget)
    (s : RAM.State b) (lane : Node → Fin b) (chunk : Node → Nat) (base k : Nat)
    (hw : 0 < b) (textFit : Mask.rectangle.span < 2^b)
    (ptr : (s.reg 0).val = base)
    (xs : List Packet) (hx : xs = firstPhase g u seeds hs caps)
    (rows : (s.reg 7).val = (Mask.queries xs).length)
    (stripes : (s.reg 6).val = k)
    (fit : base + k*(Mask.queries xs).length < 2^b)
    (rangeChunk : ∀ x ∈ g.columns, chunk x < k)
    (input : ∀ x ∈ g.columns,
      Mask.samples s (lane x) (base+chunk x*(Mask.queries xs).length) (Mask.queries xs).length =
        (Mask.queries xs).map (fun r => g.support r x)) :
    ∃ t, RAM.run (RAM.compile Mask.rectangle)
            (k*(9*(Mask.queries xs).length+7)+2) (RAM.word b 0) s = some t ∧
      Mask.Outside s t base (k*(Mask.queries xs).length) ∧
      commit caps (clip total caps (secondPhase g l
        (Mask.decodeBlocks (fun x => base+chunk x*(Mask.queries xs).length)
          t lane g.columns 0 xs) ls caps)) = commit caps (reference g seeds hs ls) := by
  rw [first_eq] at hx
  simp only [second_eq]
  exact Mask.rectangle_cut s lane chunk g.columns base k g.support caps
    (forest (seedPlan g) seeds) (lowBody g) hs ls g.distinct hw textFit ptr
    xs hx rows stripes fit rangeChunk input

end WMI.Search.Recursive


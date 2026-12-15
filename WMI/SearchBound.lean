import WMI.FrozenSearch

/-!
# Frozen search: query and source inventories

A charged return row can only occur after its matching source entry was
admitted, even when the raw child script ends at an over-budget candidate.
The orientation-wise cap therefore applies to actual queried rows.
-/
namespace WMI.Search

def rowSide (side : Bool) : Packet → Bool
  | .row (.source i _) => i == side
  | _ => false

def highStream (g : DAG) (seeds : List Seed) (hs : Seen) (c : Budget) :=
  walk id Packet.cost (forest (seedPlan g) seeds) hs c (fun _ _ => [])

private def Safe (i : Bool) (p : Skeleton) : Prop :=
  ∀ h c (k : Seen → Budget → List Packet) (z : Nat),
    (∀ h' c', (k h' c').countP (rowSide i) ≤ c' i + z) →
    (walk id Packet.cost p h c k).countP (rowSide i) ≤ c i + z

private theorem safe_forest {α : Type} (i : Bool) (f : α → Skeleton)
    (xs : List α) (h : ∀ x ∈ xs, Safe i (f x)) : Safe i (forest f xs) := by
  induction xs with
  | nil => exact fun h c _ _ hk => hk h c
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    intro s c k z hk
    rw [forest, walk]
    exact h.1 _ _ _ _ (fun s' c' => ih h.2 s' c' k z hk)

private theorem safe_seq {i : Bool} {p q : Skeleton} (hp : Safe i p) (hq : Safe i q) :
    Safe i (.seq p q) := by
  intro s c k z hk
  rw [walk]
  exact hp _ _ _ _ (fun s' c' => hq s' c' k z hk)

private theorem safe_pass {i : Bool} {a : Packet} (ha : rowSide i a = false) :
    Safe i (.emit a) := by
  intro s c k z hk
  simp only [walk, id_eq, List.countP_cons, ha, Bool.false_eq_true, ite_false, Nat.add_zero]
  split
  · exact Nat.zero_le _
  · have h := hk s (debit c a.cost)
    cases hc : a.cost with
    | idle | win => rw [hc] at h; exact h
    | charge j =>
      rw [hc] at h
      simp only [debit] at h ⊢
      split at h <;> omega

private theorem safe_guard {i : Bool} {p : Skeleton} (v : Node) (hp : Safe i p) :
    Safe i (.guard v p) := by
  intro s c k z hk
  rw [walk]
  split
  · exact hk _ _
  · exact hp _ _ _ _ hk

private theorem high_safe (i : Bool) (g : DAG) (v : Node) :
    Safe i (highTree g v) := by
  induction v using highTree.induct g with
  | case1 v ih =>
    rw [highTree.eq_1]
    apply safe_guard
    have sub := safe_forest i
      (fun w : {w // w ∈ g.highChildren v} => highTree g w.val)
      (g.highChildren v).attach (fun w _ => ih w)
    cases v with
    | target j t =>
      apply safe_seq (safe_forest _ _ _ (fun _ _ => safe_pass rfl))
      apply safe_seq sub
      apply safe_seq _ (safe_pass rfl)
      apply safe_forest
      intro a ha
      apply safe_pass
      simp only [Graph.queries] at ha
      split at ha <;> simp_all [rowSide]
    | source j s =>
      intro seen c k z hk
      simp only [opening, Graph.queries, forest, walk, id_eq, Packet.cost, cost,
        List.countP_cons, rowSide, Bool.false_eq_true, ite_false, Nat.add_zero]
      by_cases stopNow : stop c (.charge j) = true
      · simp [stopNow]
      simp only [stopNow, Bool.false_eq_true, ite_false]
      by_cases orientation : j = i
      · subst j
        have pos : 0 < c i := by simp [stop] at stopNow; omega
        have balance : c i + z = debit c (.charge i) i + (z + 1) := by
          simp [debit]; omega
        rw [balance]
        apply sub
        intro s' c'
        have := hk s' c'
        simp [stop, debit, rowSide]
        omega
      · have balance : c i + z = debit c (.charge j) i + z := by simp [debit, orientation]
        rw [balance]
        apply sub
        intro s' c'
        simpa [stop, debit, orientation, List.countP_cons, rowSide] using hk s' c'

theorem query_budget (i : Bool) (g : DAG) (seeds : List Seed) (hs : Seen) (c : Budget) :
    (highStream g seeds hs c).countP (rowSide i) ≤ c i := by
  have hh : Safe i (forest (seedPlan g) seeds) := by
    apply safe_forest
    intro seed _
    rw [seedPlan]
    apply safe_seq (safe_pass rfl)
    split
    · apply high_safe
    · exact safe_pass rfl
  exact hh hs c (fun _ _ => []) 0 (fun _ _ => Nat.zero_le _)

/-!
A source slot pays for its own entrance once. The bounds below only need
finite lists covering the relevant incoming source arcs and seeds. No
bound on a search trace or on the returned answer is an input.
-/

def fee (i : Bool) : Node → Nat
  | .source j _ => if j = i then 1 else 0
  | .target _ _ => 0

def Covers (i : Bool) (pool : Seen) (v : Node) : Prop := fee i v = 1 → v ∈ pool

structure Supply (g : DAG) (seeds : List Seed) (i : Bool) where
  high : Seen
  low : Seen
  higher : ∀ v w, w ∈ g.highChildren v → Covers i high w
  lower : ∀ v w, w ∈ g.lowChildren v → Covers i low w
  mates : ∀ v w, Packet.seed w ∈ g.queries v → Covers i low w
  initials : ∀ s ∈ seeds, Sum.elim (Covers i high) (Covers i low) s.2

def left (pool s : Seen) := (pool.filter (fun v => decide (v ∉ s))).length

theorem left_guard (i : Bool) (pool s : Seen) (v : Node)
    (cov : Covers i pool v) (fresh : v ∉ s) :
    fee i v + left pool (v :: s) ≤ left pool s := by
  let f : Node → Bool := fun w => decide (w ∉ s)
  let a : Node → Bool := fun w => decide (w ≠ v)
  have eq : left pool (v :: s) = ((pool.filter f).filter a).length := by
    rw [left, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x _
    simp [f, a]
  rw [eq]
  by_cases h : fee i v = 1
  · have hmem : v ∈ pool.filter f := List.mem_filter.mpr ⟨cov h, by simp [f, fresh]⟩
    have ht : ((pool.filter f).filter a).length < (pool.filter f).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨v, hmem, by simp [a]⟩
    rw [h, Nat.add_comm]
    exact ht
  · have hh : fee i v = 0 := by
      cases v <;> simp [fee] at h ⊢
      exact h
    rw [hh, Nat.zero_add]
    exact List.length_filter_le _ _

def paid (i : Bool) (e : Event) := decide (cost e = .charge i)

theorem opening_count (i : Bool) (f : Bool → Nat → Bool) (v : Node) :
    (opening f v).countP (paid i) = fee i v := by
  cases v with
  | source j s => simp [opening, fee, paid, cost]
  | target j s => cases j <;> simp [opening, fee] <;> split <;> simp [paid, cost]

private def LowBound (i : Bool) (pool : Seen) (p : Local) (k : Nat) : Prop :=
  ∀ s, (scan p s).1.countP (paid i) + left pool (scan p s).2 ≤ k + left pool s

private theorem low_seq {i : Bool} {p q : Local} {pool : Seen} {k m : Nat}
    (hp : LowBound i pool p k) (hq : LowBound i pool q m) :
    LowBound i pool (.seq p q) (k+m) := by
  intro s
  have h := hp s
  have h' := hq (scan p s).2
  simp only [scan, List.countP_append]
  omega

private theorem low_forest {α : Type} (i : Bool) (pool : Seen) (f : α → Local)
    (xs : List α) (h : ∀ x ∈ xs, LowBound i pool (f x) 0) :
    LowBound i pool (forest f xs) 0 := by
  induction xs with
  | nil => exact fun _ => Nat.le_refl _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    exact low_seq h.1 (ih h.2)

private theorem low_visit {g : DAG} {seeds : List Seed} {i : Bool}
    (S : Supply g seeds i) (v : Node) (hv : Covers i S.low v) :
    LowBound i S.low (visit (lowBody g) v) 0 := by
  induction v using lowBody.induct g with
  | case1 v ih =>
    have head : LowBound i S.low
        (forest Tree.emit (opening (fun j t => (g.lowMate j t).isSome) v)) (fee i v) := by
      intro s
      rw [scan_forest, opening_count]
      exact Nat.le_refl _
    have mid := low_forest i S.low (fun w : {w // w ∈ g.lowChildren v} =>
      visit (lowBody g) w.val) (g.lowChildren v).attach
      (fun w _ => ih w (S.lower _ _ w.property))
    have tail : LowBound i S.low (.emit (.ret v)) 0 := fun _ => Nat.le_refl _
    have body : LowBound i S.low (lowBody g v) (fee i v) := by
      rw [lowBody.eq_1]
      exact low_seq head (low_seq mid tail)
    intro s
    simp only [visit, scan]
    split
    · exact Nat.le_refl _
    · rename_i fresh
      rw [Nat.zero_add]
      exact Nat.le_trans (body _) (left_guard i _ _ v hv fresh)

private def Both {g : DAG} {seeds : List Seed} {i : Bool} (S : Supply g seeds i)
    (p : Plan) (k : Nat) : Prop :=
  ∀ h l, let d := direct (lowBody g) p h l
         d.2.1.countP (fun t => paid i t.event) + left S.high d.1 + left S.low d.2.2 ≤
           k + left S.high h + left S.low l

variable {g : DAG} {seeds : List Seed} {i : Bool}

private theorem both_seq {S : Supply g seeds i} {p q : Plan} {k m : Nat}
    (hp : Both S p k) (hq : Both S q m) : Both S (.seq p q) (k+m) := by
  intro h l
  have h₁ := hp h l
  have h₂ := hq (direct (lowBody g) p h l).1 (direct (lowBody g) p h l).2.2
  simp only [direct, List.countP_append] at h₁ h₂ ⊢
  omega

private theorem both_forest {α : Type} (S : Supply g seeds i) (f : α → Plan)
    (xs : List α) (h : ∀ x ∈ xs, Both S (f x) 0) :
    Both S (forest f xs) 0 := by
  induction xs with
  | nil => exact fun _ _ => Nat.le_refl _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    exact both_seq h.1 (ih h.2)

private theorem both_emit (S : Supply g seeds i) (v : Node)
    (hv : Covers i S.low v) (a : Token) (ha : a = .plain v ∨ a = .cross v) :
    Both S (.emit a) 0 := by
  intro h l
  have h₁ := low_visit S v hv l
  have h₂ : (expand (lowBody g) l a).1.countP (fun t => paid i t.event) +
      left S.low (expand (lowBody g) l a).2 ≤ 0 + left S.low l := by
    rcases ha with rfl | rfl <;> simp only [expand, List.countP_map] <;> exact h₁
  simp only [direct]
  omega

private def liftPlan (g : DAG) (p : Skeleton) : Plan :=
  materialize (table g.columns g.support) p

private theorem lift_forest {α : Type} (S : Supply g seeds i) (f : α → Skeleton)
    (xs : List α) (h : ∀ x ∈ xs, Both S (liftPlan g (f x)) 0) :
    Both S (liftPlan g (forest f xs)) 0 := by
  induction xs with
  | nil => exact fun _ _ => Nat.le_refl _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    exact both_seq h.1 (ih h.2)

private theorem lift_frame (S : Supply g seeds i) (es : List Event) :
    Both S (liftPlan g (forest (fun e => .emit (.frame e)) es)) (es.countP (paid i)) := by
  induction es with
  | nil => exact fun _ _ => Nat.le_refl _
  | cons e es ih =>
    have head : Both S (liftPlan g (.emit (.frame e))) ([e].countP (paid i)) :=
      fun _ _ => Nat.le_refl _
    rw [show e :: es = [e] ++ es from rfl, List.countP_append]
    exact both_seq head ih

private theorem lift_queries (S : Supply g seeds i) (v : Node) :
    Both S (liftPlan g (forest Tree.emit (g.queries v))) 0 := by
  apply lift_forest
  intro a ha
  cases a with
  | seed w =>
    exact both_seq (both_emit S w (S.mates v w ha) (.plain w) (Or.inl rfl))
      (show Both S .nil 0 from fun _ _ => Nat.le_refl _)
  | frame e =>
    simp only [Graph.queries] at ha
    split at ha <;> first | simp at ha | split at ha <;> simp at ha
  | row r =>
    apply both_forest
    intro tok ht
    simp only [Packet.tokens, List.mem_map] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    have hc : Covers i S.low w := by
      have hs := (List.mem_filter.mp hw).2
      cases w with
      | target => simp [Covers, fee]
      | source => cases r <;> simp [Graph.support] at hs
    exact both_emit S w hc _ (Or.inr rfl)

private theorem lift_high (S : Supply g seeds i) (v : Node) (hv : Covers i S.high v) :
    Both S (liftPlan g (highTree g v)) 0 := by
  induction v using highTree.induct g with
  | case1 v ih =>
    have head := lift_frame S (opening (fun j t => (g.highMate j t).isSome) v)
    rw [opening_count] at head
    have mid := lift_forest S (fun w : {w // w ∈ g.highChildren v} =>
      highTree g w.val) (g.highChildren v).attach (fun w _ => ih w (S.higher _ _ w.property))
    have tail : Both S (liftPlan g (.emit (.frame (.ret v)))) 0 :=
      fun _ _ => Nat.le_refl _
    have body := both_seq head (both_seq mid (both_seq (lift_queries S v) tail))
    intro h l
    rw [highTree.eq_1]
    simp only [liftPlan, materialize, direct]
    split
    · exact Nat.le_refl _
    · rename_i fresh
      refine Nat.le_trans (body (v :: h) l) ?_
      have hl := left_guard i _ _ v hv fresh
      omega

private theorem seeds_bound (S : Supply g seeds i) :
    Both S (liftPlan g (forest (seedPlan g) seeds)) 0 := by
  apply lift_forest
  intro seed hs
  have head : Both S (liftPlan g (.emit (.frame (.marker seed.1)))) 0 :=
    fun _ _ => Nat.le_refl _
  have hc := S.initials seed hs
  rw [seedPlan]
  simp only [liftPlan, materialize]
  refine both_seq (m := 0) head ?_
  cases he : seed.2 with
  | inl v =>
    rw [he] at hc
    exact lift_high S v hc
  | inr v =>
    rw [he] at hc
    exact both_seq (both_emit S v hc (.plain v) (Or.inl rfl))
      (show Both S .nil 0 from fun _ _ => Nat.le_refl _)

theorem quantity_le_paid (i : Bool) (ts : List Tick) :
    quantity i ts ≤ ts.countP (fun t => paid i t.event) := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [quantity, List.countP_cons]
    unfold paid at ih ⊢
    change _ ≤ _ + (if decide (total t = .charge i) then 1 else 0)
    cases hc : total t with
    | win => exact Nat.zero_le _
    | idle => simpa using ih
    | charge j =>
      by_cases h : i = j
      · subst j; simpa using Nat.succ_le_succ ih
      · simpa [h, Ne.symm h] using ih

theorem source_inventory (S : Supply g seeds i) (hs ls : Seen) :
    quantity i (reference g seeds hs ls) ≤ left S.high hs + left S.low ls := by
  apply Nat.le_trans (quantity_le_paid _ _)
  have h := seeds_bound S hs ls
  unfold reference
  unfold liftPlan at h
  simp only at h ⊢
  omega

theorem inventory_doubling {r n : Nat} (hr : 0 < r)
    (H : Supply g seeds false) (L : Supply g seeds true) (hs ls : Seen)
    (ha : H.high.length + H.low.length ≤ r)
    (hb : L.high.length + L.low.length ≤ n) :
    ∃ h, doubling r n g seeds hs ls = some (h, answer (reference g seeds hs ls)) ∧
      fits (normal r n h) (reference g seeds hs ls) ∧
      (h = 1 ∨ ∃ b, h = min (2*b) r ∧
        (b < quantity false (reference g seeds hs ls) ∨
          n*b < r * quantity true (reference g seeds hs ls))) := by
  apply certified_doubling hr
  · exact Nat.le_trans (source_inventory H _ _) (Nat.le_trans
      (Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)) ha)
  · exact Nat.le_trans (source_inventory L _ _) (Nat.le_trans
      (Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)) hb)

end WMI.Search

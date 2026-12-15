import WMI.SearchBound

/-!
# Serial first-entry accounting for all frozen epochs of a Step

The uncapped traversal may speculate beyond the first terminal. We count
only the actual prefix, retaining high/low slot identity until charging.
It is enough that successive epoch inputs retain previously consumed source
slots (and may additionally delete arbitrary other slots); they need not
use the same edges or retain any speculative child results.
-/
namespace WMI.Search.History

structure Fresh (pool before xs after : Seen) : Prop where
  keep : before ⊆ after
  add : xs ⊆ after
  legal : xs ⊆ pool
  newEntry : ∀ v ∈ xs, v ∉ before
  unique : xs.Nodup

variable {pool a b c xs ys : Seen}

theorem Fresh.empty (pool a : Seen) : Fresh pool a [] a :=
  ⟨List.Subset.refl _, List.nil_subset _, List.nil_subset _, by simp, List.nodup_nil⟩

theorem Fresh.append (u : Fresh pool a xs b) (v : Fresh pool b ys c) :
    Fresh pool a (xs ++ ys) c := by
  refine ⟨u.keep.trans v.keep, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact v.keep (u.add hx)
    · exact v.add hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact u.legal hx
    · exact v.legal hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact u.newEntry _ hx
    · exact fun hy => v.newEntry _ hx (u.keep hy)
  · apply List.nodup_append.mpr
    refine ⟨u.unique, v.unique, ?_⟩
    intro x hx y hy eq
    subst y
    exact v.newEntry _ hy (u.add hx)

theorem Fresh.truncate (u : Fresh pool a xs b) (sub : ys.Sublist xs) :
    Fresh pool a ys (ys ++ a) :=
  ⟨List.subset_append_right _ _, List.subset_append_left _ _, sub.subset.trans u.legal,
   fun x hx => u.newEntry x (sub.subset hx), u.unique.sublist sub⟩

theorem Fresh.relax {pool' d : Seen} (u : Fresh pool a xs b)
    (p : pool ⊆ pool') (e : b ⊆ d) : Fresh pool' a xs d :=
  ⟨u.keep.trans e, u.add.trans e, u.legal.trans p, u.newEntry, u.unique⟩

def source (i : Bool) : Event → Option Node
  | .enter j n => if j = i then some (.source j n) else none
  | _ => none

def high (i : Bool) : Tick → Option Node
  | .high e => source i e
  | .low _ => none

def low (i : Bool) : Tick → Option Node
  | .low e => source i e
  | .high _ => none

private theorem opens {i : Bool} (f : Bool → Nat → Bool) (v : Node)
    (hc : Covers i pool v) (fresh : v ∉ a) :
    Fresh pool a ((opening f v).filterMap (source i)) (v :: a) := by
  have z : Fresh pool a [] (v :: a) :=
    (Fresh.empty pool a).relax (List.Subset.refl _)
      (List.subset_cons_of_subset v (List.Subset.refl _))
  cases v with
  | target j t =>
    cases j <;> simp [opening] <;> split <;> exact z
  | source j s =>
    by_cases h : j = i
    · subst j
      have hm := hc (by simp [fee])
      simp [opening, source]
      exact ⟨z.keep, by simp, by simpa, by simpa, by simp⟩
    · simpa [opening, source, h] using z

private def LocalFresh (i : Bool) (pool : Seen) (p : Local) : Prop :=
  ∀ a, Fresh pool a ((scan p a).1.filterMap (source i)) (scan p a).2

private theorem local_seq {p q : Local} {i : Bool}
    (hp : LocalFresh i pool p) (hq : LocalFresh i pool q) :
    LocalFresh i pool (.seq p q) := by
  intro s
  simp only [scan, List.filterMap_append]
  exact (hp s).append (hq _)

private theorem local_forest {α : Type} (i : Bool) (pool : Seen) (f : α → Local)
    (ls : List α) (h : ∀ x ∈ ls, LocalFresh i pool (f x)) :
    LocalFresh i pool (forest f ls) := by
  induction ls with
  | nil => exact Fresh.empty pool
  | cons x ls ih =>
    rw [List.forall_mem_cons] at h
    exact local_seq h.1 (ih h.2)

variable {g : DAG} {seeds : List Seed} {i : Bool}

private theorem local_visit (S : Supply g seeds i) (v : Node) (hc : Covers i S.low v) :
    LocalFresh i S.low (visit (lowBody g) v) := by
  induction v using lowBody.induct g with
  | case1 v ih =>
    have mid := local_forest i S.low (fun w : {w // w ∈ g.lowChildren v} =>
      visit (lowBody g) w.val) (g.lowChildren v).attach
      (fun w _ => ih w (S.lower _ _ w.property))
    have tail : LocalFresh i S.low (.emit (.ret v)) := Fresh.empty S.low
    intro s
    simp only [visit, scan]
    split
    · exact Fresh.empty _ _
    · rename_i fresh
      rw [lowBody.eq_1]
      rw [scan, scan_forest]
      simp only [List.filterMap_append]
      exact (opens _ v hc fresh).append ((local_seq mid tail) _)

private def Invariant (S : Supply g seeds i) (p : Plan) : Prop :=
  ∀ h l, let d := direct (lowBody g) p h l
         Fresh S.high h (d.2.1.filterMap (high i)) d.1 ∧
         Fresh S.low l (d.2.1.filterMap (low i)) d.2.2

private theorem inv_seq {S : Supply g seeds i} {p q : Plan}
    (hp : Invariant S p) (hq : Invariant S q) : Invariant S (.seq p q) := by
  intro h l
  have h₁ := hp h l
  have h₂ := hq (direct (lowBody g) p h l).1 (direct (lowBody g) p h l).2.2
  simp only [direct, List.filterMap_append]
  exact ⟨h₁.1.append h₂.1, h₁.2.append h₂.2⟩

private theorem inv_nil (S : Supply g seeds i) : Invariant S .nil :=
  fun h l => ⟨Fresh.empty _ h, Fresh.empty _ l⟩

private theorem inv_forest {α : Type} (S : Supply g seeds i) (f : α → Plan)
    (ls : List α) (h : ∀ x ∈ ls, Invariant S (f x)) :
    Invariant S (forest f ls) := by
  induction ls with
  | nil => exact inv_nil S
  | cons x ls ih =>
    rw [List.forall_mem_cons] at h
    exact inv_seq h.1 (ih h.2)

private theorem filter_const {α β : Type} (l : List α) :
    l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l <;> simp_all

private theorem inv_emit (S : Supply g seeds i) (v : Node)
    (hv : Covers i S.low v) (a : Token) (ha : a = .plain v ∨ a = .cross v) :
    Invariant S (.emit a) := by
  intro h l
  have hl := local_visit S v hv l
  rcases ha with rfl | rfl <;>
    simp only [direct, expand, List.filterMap_map] <;>
    refine ⟨?_, hl⟩ <;>
    change Fresh S.high h (List.filterMap (fun _ : Event => (none : Option Node)) _) h <;>
    rw [filter_const] <;> exact Fresh.empty _ _

private def lift (g : DAG) (p : Skeleton) : Plan :=
  materialize (table g.columns g.support) p

private theorem lift_forest {α : Type} (S : Supply g seeds i) (f : α → Skeleton)
    (ls : List α) (h : ∀ x ∈ ls, Invariant S (lift g (f x))) :
    Invariant S (lift g (forest f ls)) := by
  induction ls with
  | nil => exact inv_nil S
  | cons x ls ih =>
    rw [List.forall_mem_cons] at h
    exact inv_seq h.1 (ih h.2)

private theorem inv_queries (S : Supply g seeds i) (v : Node) :
    Invariant S (lift g (forest Tree.emit (g.queries v))) := by
  apply lift_forest
  intro a ha
  cases a with
  | seed w =>
    exact inv_seq (inv_emit S w (S.mates v w ha) (.plain w) (Or.inl rfl)) (inv_nil S)
  | frame e =>
    simp only [Graph.queries] at ha
    split at ha <;> first | simp at ha | split at ha <;> simp at ha
  | row r =>
    apply inv_forest
    intro tok ht
    simp only [Packet.tokens, List.mem_map] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    have hc : Covers i S.low w := by
      have hs := (List.mem_filter.mp hw).2
      cases w with
      | target => simp [Covers, fee]
      | source => cases r <;> simp [Graph.support] at hs
    exact inv_emit S w hc _ (Or.inr rfl)

private theorem frame (g : DAG) (es : List Event) (h l : Seen) :
    direct (lowBody g) (lift g (forest (fun e => .emit (.frame e)) es)) h l =
      (h, es.map Tick.high, l) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [forest, lift, materialize, Packet.tokens, direct, expand, List.map_cons,
      List.append_nil, List.singleton_append] at ih ⊢
    rw [ih]

private theorem inv_high (S : Supply g seeds i) (v : Node) (hv : Covers i S.high v) :
    Invariant S (lift g (highTree g v)) := by
  induction v using highTree.induct g with
  | case1 v ih =>
    have mid := lift_forest S (fun w : {w // w ∈ g.highChildren v} =>
      highTree g w.val) (g.highChildren v).attach (fun w _ => ih w (S.higher _ _ w.property))
    have tail : Invariant S (lift g (.emit (.frame (.ret v)))) :=
      fun h l => ⟨Fresh.empty _ h, Fresh.empty _ l⟩
    have body := inv_seq mid (inv_seq (inv_queries S v) tail)
    intro h l
    rw [highTree.eq_1]
    unfold lift
    rw [materialize, direct]
    split
    · exact ⟨Fresh.empty _ _, Fresh.empty _ _⟩
    · rename_i fresh
      rw [materialize, direct]
      have hh := frame g (opening (fun j t => (g.highMate j t).isSome) v) (v :: h) l
      unfold lift at hh
      rw [hh]
      simp only [List.filterMap_append, List.filterMap_map]
      have hb := body (v :: h) l
      refine ⟨(opens _ v hv fresh).append hb.1, ?_⟩
      have z : low i ∘ Tick.high = fun _ => none := rfl
      rw [z, filter_const, List.nil_append]
      exact hb.2

private theorem inv_all (S : Supply g seeds i) :
    Invariant S (lift g (forest (seedPlan g) seeds)) := by
  apply lift_forest
  intro seed hs
  have start : Invariant S (lift g (.emit (.frame (.marker seed.1)))) :=
    fun h l => ⟨Fresh.empty _ h, Fresh.empty _ l⟩
  have hc := S.initials seed hs
  rw [seedPlan]
  simp only [lift, materialize]
  refine inv_seq start ?_
  cases he : seed.2 with
  | inl v =>
    rw [he] at hc
    exact inv_high S v hc
  | inr v =>
    rw [he] at hc
    exact inv_seq (inv_emit S v hc (.plain v) (Or.inl rfl)) (inv_nil S)

def through : List Tick → List Tick
  | [] => []
  | t :: ts => t :: if total t = .win then [] else through ts

theorem through_sub (ts : List Tick) : (through ts).Sublist ts := by
  induction ts with
  | nil => exact List.Sublist.refl _
  | cons t ts ih =>
    rw [through]
    split
    · exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · exact List.Sublist.cons_cons _ ih

theorem charge_count (i : Bool) (ts : List Tick) :
    quantity i ts = ((through ts).filterMap (high i)).length +
      ((through ts).filterMap (low i)).length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [through, quantity]
    cases t with
    | high e | low e =>
      cases e <;>
        simp [List.filterMap_cons, high, low, source, total, Tick.event, cost] <;>
        first | exact ih | rfl | split <;> simp_all [Ne.symm] <;> omega

def claims (i : Bool) (g : DAG) (seeds : List Seed) (h l : Seen) :=
  let ts := through (reference g seeds h l)
  (ts.filterMap (high i), ts.filterMap (low i))

theorem epoch_fresh (S : Supply g seeds i) (h l : Seen) :
    let (x,y) := claims i g seeds h l
    Fresh S.high h x (x ++ h) ∧ Fresh S.low l y (y ++ l) := by
  have hi := inv_all S h l
  have sub := through_sub (reference g seeds h l)
  exact ⟨hi.1.truncate (sub.filterMap (high i)), hi.2.truncate (sub.filterMap (low i))⟩

/-- Ordered initialization facts from GX. The state after the last
epoch also has an entry, storing its final holes. Across epochs one may
change every dictionary edge and remove more vertices. -/
structure Step (side : Bool) (k : Nat) where
  graph : Nat → DAG
  roots : Nat → List Seed
  hs : Nat → Seen
  ls : Nat → Seen
  hiPool : Seen
  loPool : Seen
  supply : ∀ j, j < k → Supply (graph j) (roots j) side
  highPart : ∀ j (hj : j < k), (supply j hj).high ⊆ hiPool
  lowPart : ∀ j (hj : j < k), (supply j hj).low ⊆ loPool
  keepHigh : ∀ j, j < k →
    (claims side (graph j) (roots j) (hs j) (ls j)).1 ++ hs j ⊆ hs (j+1)
  keepLow : ∀ j, j < k →
    (claims side (graph j) (roots j) (hs j) (ls j)).2 ++ ls j ⊆ ls (j+1)

namespace Step

variable {k : Nat} (S : Step i k)

def slots (j : Nat) := claims i (S.graph j) (S.roots j) (S.hs j) (S.ls j)

def transcript (j : Nat) := reference (S.graph j) (S.roots j) (S.hs j) (S.ls j)

def log : Nat → Seen × Seen
  | 0 => ([],[])
  | j+1 =>
    let prev := log j
    (prev.1 ++ (S.slots j).1, prev.2 ++ (S.slots j).2)

def used : Nat → Nat
  | 0 => 0
  | j+1 => used j + quantity i (S.transcript j)

theorem legal (j : Nat) (hj : j ≤ k) :
    Fresh S.hiPool (S.hs 0) (S.log j).1 (S.hs j) ∧
    Fresh S.loPool (S.ls 0) (S.log j).2 (S.ls j) := by
  induction j with
  | zero => exact ⟨Fresh.empty _ _, Fresh.empty _ _⟩
  | succ j ih =>
    have h : j < k := hj
    have hp := ih (Nat.le_of_lt h)
    have next := epoch_fresh (S.supply j h) (S.hs j) (S.ls j)
    exact ⟨hp.1.append (next.1.relax (S.highPart _ h) (S.keepHigh _ h)),
           hp.2.append (next.2.relax (S.lowPart _ h) (S.keepLow _ h))⟩

theorem used_eq (j : Nat) :
    S.used j = (S.log j).1.length + (S.log j).2.length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : quantity i (S.transcript j) =
        (S.slots j).1.length + (S.slots j).2.length := charge_count i _
    rw [used, ih, h, log]
    simp only [List.length_append]
    omega

/-- Multi-epoch first-entry bound. In particular the Step starts with
at most r (resp. n) source slots, not a fresh inventory every epoch. -/
theorem used_le : S.used k ≤ S.hiPool.length + S.loPool.length := by
  have h := S.legal k (Nat.le_refl _)
  rw [S.used_eq]
  exact Nat.add_le_add (h.1.unique.length_le_of_subset h.1.legal)
      (h.2.unique.length_le_of_subset h.2.legal)

end Step

end WMI.Search.History


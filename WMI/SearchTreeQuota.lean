import WMI.SearchTreeStride
import WMI.SearchBound

/-!
# Local query budgets for arbitrary projected forests

The continuation argument of SearchBound is repeated here with the
new token forest, including arbitrary paid or passive frame records.
The physical row count is exactly the orientation-specific count even
when a child clips early.
-/
namespace WMI.Search.Build.Quota
open WMI.Search.Cut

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
      by_cases stopNow : Search.stop c (.charge j) = true
      · simp [stopNow]
      simp only [stopNow, Bool.false_eq_true, ite_false]
      by_cases orientation : j = i
      · subst j
        have pos : 0 < c i := by simp [Search.stop] at stopNow; omega
        have balance : c i + z = debit c (.charge i) i + (z + 1) := by
          simp [debit]; omega
        rw [balance]
        apply sub
        intro s' c'
        have := hk s' c'
        simp [Search.stop, debit, rowSide]
        omega
      · have balance : c i + z = debit c (.charge j) i + z := by simp [debit, orientation]
        rw [balance]
        apply sub
        intro s' c'
        simpa [Search.stop, debit, orientation, List.countP_cons, rowSide] using hk s' c'


variable {V : Seen} {f : Frozen} {xs : List Token} {ys : List Packet} {caps : Budget}

theorem budget (i : Bool) (f : Frozen) (xs : List Token) (c : Budget) :
    (Nested.result f xs c).countP (rowSide i) ≤ c i := by
  have hh : Safe i (forest (Atom.forestHigh f) xs) := by
    apply safe_forest
    intro x _
    cases x with
    | keep => exact safe_pass rfl
    | plain | cross =>
      rw [Atom.forestHigh,Atom.highCall]
      split
      · exact high_safe _ _ _
      · exact safe_pass rfl
  have h := hh [] c (fun _ _ => []) 0 (fun _ _ => Nat.zero_le _)
  rw [walk_eq,List.map_id] at h
  exact h

theorem physical (paired : Dual.Paired ys) (i : Bool) :
    (Dual.inputs i ys).length = ys.countP (rowSide i) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have tail := ih paired.2
    unfold Dual.inputs at tail ⊢
    rcases y with _|_|(⟨j,g⟩|_)
    · exact tail
    · exact tail
    · cases j <;> cases i <;> simp [Mask.queries,Dual.side,rowSide] at tail ⊢ <;> exact tail
    · exact False.elim (show False from paired.1)

theorem quota (f : Frozen) (xs : List Token) (c : Budget) (i : Bool) :
    (Dual.inputs i (Nested.result f xs c)).length ≤ c i :=
  (physical (Dual.paired _ _ _) _).trans_le (budget _ _ _ _)

theorem member (ok : ∀ a∈ys, Ticket V f a) (paired : Dual.Paired ys) (i : Bool)
    (v : Node) (mem : v∈Dual.inputs i ys) : v∈V ∧ ∃ g, v=.source i g := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rcases y with _|_|(⟨j,g⟩|_)
    · exact ih tail paired.2 mem
    · exact ih tail paired.2 mem
    · simp only [Dual.inputs,Mask.queries,List.mem_filter,List.mem_cons] at mem
      obtain ⟨rfl|hx,side⟩ := mem
      · have eq : j=i := beq_iff_eq.mp side
        subst j;exact ⟨head,_,rfl⟩
      · exact ih tail paired.2 (List.mem_filter.mpr ⟨hx,side⟩)
    · exact False.elim (show False from paired.1)

end WMI.Search.Build.Quota

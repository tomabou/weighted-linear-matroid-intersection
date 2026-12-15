import Std

/-!
# Tie-preserving topological number compression

The numerical priority of an endpoint is distinct from the stable label order
used to break ties in the search. Count *all* smaller keys, including their
multiplicities. This can leave gaps, but never separates equal keys. The
result is the first index of the tied block in any sorted copy. It is bounded
by the number of endpoints, even if adjustments repeat across many Steps.

`compress` is a scalar specification, not the linear-time radix implementation.
A separate sorted-stream lemma describes a one-pass alternative once keys have
been sorted. Neither definition by itself is a costed machine program.
-/
namespace WMI

/-- Zero-based first position among all keys equal to `key` in sorted order. -/
def compress (keys : List Nat) (key : Nat) : Nat :=
  (keys.filter fun x => x < key).length

variable {keys : List Nat} {x y : Nat}

@[simp] theorem compress_nil (x : Nat) : compress [] x = 0 := rfl

theorem compress_cons (k : Nat) (ks : List Nat) (x : Nat) :
    compress (k :: ks) x = compress ks x + (if k < x then 1 else 0) := by
  by_cases h : k < x <;> simp [compress, h]

theorem compress_le_length (keys : List Nat) (key : Nat) :
    compress keys key ≤ keys.length := List.length_filter_le _ _

theorem compress_lt_length (h : x ∈ keys) : compress keys x < keys.length := by
  induction keys with
  | nil => simp at h
  | cons k ks ih =>
    rw [List.length_cons, compress_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
      exact Nat.lt_succ_of_le (compress_le_length _ _)
    · have := ih hm
      split <;> omega

theorem compress_mono (keys : List Nat) (h : x ≤ y) :
    compress keys x ≤ compress keys y := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [compress_cons, compress_cons]
    split <;> split <;> omega

theorem compress_strict (hx : x ∈ keys) (h : x < y) :
    compress keys x < compress keys y := by
  induction keys with
  | nil => simp at hx
  | cons k ks ih =>
    rw [compress_cons, compress_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · have := compress_mono ks (Nat.le_of_lt h)
      simp [h]; omega
    · have := ih hm
      split <;> split <;> omega

theorem compress_lt_iff (hx : x ∈ keys) :
    compress keys x < compress keys y ↔ x < y := by
  refine ⟨fun h => ?_, compress_strict hx⟩
  by_cases hxy : y ≤ x
  · exact False.elim ((Nat.not_le.mpr h) (compress_mono keys hxy))
  · omega

theorem compress_le_iff (hy : y ∈ keys) :
    compress keys x ≤ compress keys y ↔ x ≤ y := by
  have := compress_lt_iff (y := x) hy
  omega

theorem compress_eq_iff (hx : x ∈ keys) (hy : y ∈ keys) :
    compress keys x = compress keys y ↔ x = y := by
  have := compress_le_iff (x := x) hy
  have := compress_le_iff (x := y) hx
  omega

/-- Reordering to a sorted list does not change any compressed number. -/
theorem compress_perm {ks : List Nat} (h : keys.Perm ks) (x : Nat) :
    compress keys x = compress ks x := (h.filter _).length_eq

/-- A right/left label breaks ties only *after* comparing numerical priorities. -/
theorem compress_priority (hx : x ∈ keys) (hy : y ∈ keys) (tie : Prop) :
    (compress keys y < compress keys x ∨ compress keys x = compress keys y ∧ tie)
      ↔ y < x ∨ x = y ∧ tie := by
  rw [compress_lt_iff hy, compress_eq_iff hx hy]

/-- Unsigned key for the lexicographic Hungarian priority update. -/
def priorityKey (top adjustment old : Nat) : Nat := old + adjustment * (top + 1)

variable {top a b u v D : Nat}

theorem priorityKey_lt_next (hu : u ≤ top) (h : a < b) :
    priorityKey top a u < priorityKey top b v := by
  have hp := Nat.mul_le_mul_right (top+1) h
  rw [Nat.succ_mul] at hp
  unfold priorityKey
  omega

theorem priorityKey_bound (hu : u ≤ top) (ha : a ≤ D) :
    priorityKey top a u < (D + 1) * (top + 1) := by
  simpa [priorityKey] using priorityKey_lt_next (a := a) (v := 0) hu (Nat.lt_succ_of_le ha)

theorem priorityKey_lt_iff (hu : u ≤ top) (hv : v ≤ top) :
    priorityKey top a u < priorityKey top b v ↔ a < b ∨ a = b ∧ u < v := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact iff_of_true (priorityKey_lt_next hu h) (Or.inl h)
  · subst b; simp [priorityKey]
  · have := priorityKey_lt_next (v := u) hv h
    omega

theorem priorityKey_eq_iff (hu : u ≤ top) (hv : v ≤ top) :
    priorityKey top a u = priorityKey top b v ↔ a = b ∧ u = v := by
  have := priorityKey_lt_iff (a := a) (b := b) hu hv
  have := priorityKey_lt_iff (a := b) (b := a) hv hu
  omega

theorem compress_lex (hu : u ≤ top) (hv : v ≤ top)
    (hm : priorityKey top a u ∈ keys) :
    compress keys (priorityKey top a u) < compress keys (priorityKey top b v)
      ↔ a < b ∨ a = b ∧ u < v := by
  rw [compress_lt_iff hm, priorityKey_lt_iff hu hv]

theorem compress_lex_tie (hu : u ≤ top) (hv : v ≤ top)
    (hm : priorityKey top a u ∈ keys) (hn : priorityKey top b v ∈ keys) :
    compress keys (priorityKey top a u) = compress keys (priorityKey top b v)
      ↔ a = b ∧ u = v := by
  rw [compress_eq_iff hm hn, priorityKey_eq_iff hu hv]


section Stream

/-- A single scan of a sorted stream: carry (position, rank of the first
element). On a tie, carry the old rank instead of assigning a fresh one. -/
def rankStream (i start : Nat) : List Nat → List Nat
  | [] => []
  | [_] => [start]
  | x :: y :: ys => start :: rankStream (i + 1) (if x = y then start else i + 1) (y :: ys)

/-- The first element of a tied block has rank equal to its position. -/
theorem compress_at_start (pre : List Nat) {xs : List Nat} {k : Nat}
    (hpre : ∀ z ∈ pre, z < k) (hxs : ∀ z ∈ xs, k ≤ z) :
    compress (pre ++ xs) k = pre.length := by
  have hp : (pre.filter fun x => x < k) = pre :=
    List.filter_eq_self.mpr (fun z hz => decide_eq_true (hpre z hz))
  have hs : (xs.filter fun x => x < k) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro z hz
    simp [Nat.not_lt.mpr (hxs z hz)]
  rw [compress, List.filter_append, hp, hs, List.append_nil]

private theorem rankStream_aux (xs pre : List Nat) (start : Nat)
    (hs : (pre ++ xs).Pairwise (· ≤ ·))
    (hf : ∀ x ys, xs = x :: ys → start = compress (pre ++ xs) x) :
    rankStream pre.length start xs = xs.map (compress (pre ++ xs)) := by
  induction xs generalizing pre start with
  | nil => rfl
  | cons x xs ih =>
    have hx := hf x xs rfl
    cases xs with
    | nil => simp [rankStream, hx]
    | cons y ys =>
      rw [List.map_cons, rankStream]
      refine congr (congrArg List.cons hx) ?_
      have hh : (pre ++ [x] ++ y :: ys).Pairwise (· ≤ ·) := by
        simpa using hs
      have hfirst : ∀ z zs, y :: ys = z :: zs →
          (if x = y then start else pre.length + 1) = compress (pre ++ [x] ++ y :: ys) z := by
        intro z zs hz
        cases hz
        by_cases he : x = y
        · simp [he, hx]
        rw [ite_eq_right he]
        have hsorted := List.pairwise_append.mp hs
        have hxy : x < y := Nat.lt_of_le_of_ne
          ((List.pairwise_cons.mp hsorted.2.1).1 y (by simp)) he
        have hp : ∀ z ∈ pre ++ [x], z < y := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact Nat.lt_of_le_of_lt (hsorted.2.2 z hz x (by simp)) hxy
          · simpa [List.mem_singleton.mp hz] using hxy
        have ht : ∀ z ∈ y :: ys, y ≤ z := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp (List.pairwise_append.mp hh).2.1).1 z hz
        rw [compress_at_start _ hp ht]
        simp
      simpa using ih (pre ++ [x]) (if x = y then start else pre.length + 1) hh hfirst

/-- Scan correctness for *any* permutation into sorted order, covering
equal-key runs straddling arbitrary pass boundaries. -/
theorem rankStream_correct {sorted : List Nat} (h : sorted.Perm keys)
    (hs : sorted.Pairwise (· ≤ ·)) :
    rankStream 0 0 sorted = sorted.map (compress keys) := by
  have hf : ∀ x ys, sorted = x :: ys → 0 = compress ([] ++ sorted) x := by
    intro x ys he
    subst sorted
    refine (compress_at_start [] (by simp) ?_).symm
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hs).1 z hz
  have hm := rankStream_aux sorted [] 0 (by simpa using hs) hf
  simp only [List.nil_append, List.length_nil] at hm
  exact hm.trans (List.map_congr_left (fun x _ => compress_perm h x))

end Stream
end WMI

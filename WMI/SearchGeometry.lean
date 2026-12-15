import WMI.SearchRecursive

/-!
# Rank-sized topology in arbitrarily wide instances

For each scarce role (a left source or a right target), split both just
above and just below its fixed priority. The median tree has at most
twice as many cuts as scarce roles. Exchange arcs cannot survive inside
a leaf. A leaf can still have mate arcs and incoming calls.
-/
namespace WMI.Search.Geometry
open Recursive

def height : Splits → Nat
  | .leaf => 0
  | .node _ u l => max (height u) (height l) + 1

def cuts : Splits → Nat
  | .leaf => 0
  | .node _ u l => cuts u + cuts l + 1

def path (x : Nat) : Splits → List Bool
  | .leaf => []
  | .node t u l => if t ≤ x then true :: path x u else false :: path x l

def median : Nat → List Nat → Splits
  | 0, _ => .leaf
  | d+1, xs =>
    if h : xs.length / 2 < xs.length then
      .node xs[xs.length/2]
        (median d (xs.drop (xs.length/2+1))) (median d (xs.take (xs.length/2)))
    else .leaf

theorem height_bound (d : Nat) (xs : List Nat) :
    height (median d xs) ≤ d := by
  induction d generalizing xs with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [median]
    split
    · rw [height]; exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _, ih _⟩)
    · exact Nat.zero_le _

theorem cut_count (d : Nat) (xs : List Nat) (size : xs.length < 2^d) :
    cuts (median d xs) = xs.length := by
  induction d generalizing xs with
  | zero =>
    simp only [Nat.pow_zero] at size
    simp only [median, cuts]
    omega
  | succ d ih =>
    rw [Nat.pow_succ] at size
    rw [median]
    split
    · rw [cuts, ih _ (by rw [List.length_drop]; omega),
        ih _ (by rw [List.length_take]; omega), List.length_take, List.length_drop]
      omega
    · rw [cuts]; omega

theorem separates (d : Nat) (xs : List Nat) (size : xs.length < 2^d)
    (sorted : xs.Pairwise (· ≤ ·)) {x y z : Nat} (atCut : z ∈ xs)
    (below : y < z) (above : z ≤ x) :
    path x (median d xs) ≠ path y (median d xs) := by
  induction d generalizing xs with
  | zero =>
    have hp := List.length_pos_of_mem atCut
    rw [Nat.pow_zero] at size
    omega
  | succ d ih =>
    rw [Nat.pow_succ] at size
    have hp := List.length_pos_of_mem atCut
    let m := xs.length / 2
    have h : m < xs.length := by unfold m; omega
    have eq : xs.take m ++ xs[m] :: xs.drop (m+1) = xs := by
      rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
    have parts := List.pairwise_append.mp (eq.symm ▸ sorted :
      (xs.take m ++ xs[m] :: xs.drop (m+1)).Pairwise (· ≤ ·))
    have greater := List.pairwise_cons.mp parts.2.1
    have mem : z ∈ xs.take m ∨ z = xs[m] ∨ z ∈ xs.drop (m+1) := by
      have hz : z ∈ xs.take m ++ xs[m] :: xs.drop (m+1) := by rw [eq]; exact atCut
      simpa only [List.mem_append, List.mem_cons] using hz
    rw [median, dite_eq_left h, path, path]
    by_cases high : xs[m] ≤ y
    · have hx : xs[m] ≤ x := by omega
      rw [ite_eq_left hx, ite_eq_left high]
      have hz : z ∈ xs.drop (m+1) := by
        rcases mem with hz | hz | hz
        · have := parts.2.2 z hz xs[m] (List.mem_cons_self ..)
          omega
        · omega
        · exact hz
      have sz : (xs.drop (m+1)).length < 2^d := by rw [List.length_drop]; unfold m; omega
      exact fun he => ih _ sz greater.2 hz (List.cons.inj he).2
    · by_cases hx : xs[m] ≤ x
      · rw [ite_eq_left hx, ite_eq_right high]
        simp
      · rw [ite_eq_right hx, ite_eq_right high]
        have hz : z ∈ xs.take m := by
          rcases mem with hz | hz | hz
          · exact hz
          · omega
          · have := greater.1 z hz
            omega
        have sz : (xs.take m).length < 2^d := by rw [List.length_take]; unfold m; omega
        exact fun he => ih _ sz parts.1 hz (List.cons.inj he).2

def breakpoints (positions : List Nat) :=
  (positions.flatMap (fun p => [p,p+1])).mergeSort (fun x y => decide (x ≤ y))

theorem sorted_breakpoints (positions : List Nat) :
    (breakpoints positions).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by simp; omega) (by simp; omega) (positions.flatMap (fun p => [p,p+1]))
  simpa only [decide_eq_true_eq, breakpoints] using h

theorem length_breakpoints (positions : List Nat) :
    (breakpoints positions).length = 2*positions.length := by
  unfold breakpoints
  rw [List.length_mergeSort]
  induction positions with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.mul_add]

def hierarchy (positions : List Nat) :=
  median ((2*positions.length).log2+1) (breakpoints positions)

theorem hierarchy_count (positions : List Nat) :
    cuts (hierarchy positions) = 2*positions.length := by
  unfold hierarchy
  rw [cut_count _ _ (by rw [length_breakpoints]; exact Nat.lt_log2_self),
      length_breakpoints]

theorem hierarchy_height {r : Nat} (pos : List Nat)
    (sparse : pos.length ≤ 2*r) :
    height (hierarchy pos) ≤ r.log2+3 := by
  refine Nat.le_trans (height_bound _ _) ?_
  by_cases h : 2*pos.length = 0
  · rw [h]; simp
  · have hb : 2*pos.length < 2^(r.log2+3) := by
      have hc := Nat.lt_log2_self (n:=r)
      rw [show r.log2+3 = (r.log2+1)+2 by omega, Nat.pow_add]
      omega
    exact (Nat.log2_lt h).mpr hb

theorem separates_heavy (pos : List Nat) {x y : Nat} (edge : y < x)
    (heavy : x ∈ pos ∨ y ∈ pos) :
    path x (hierarchy pos) ≠ path y (hierarchy pos) := by
  have size : (breakpoints pos).length < 2^((2*pos.length).log2+1) := by
    rw [length_breakpoints]
    exact Nat.lt_log2_self
  rcases heavy with hx | hy
  · refine separates _ _ size (sorted_breakpoints pos) (z:=x) ?_ edge (Nat.le_refl x)
    apply List.mem_mergeSort.mpr
    exact List.mem_flatMap.mpr ⟨x,hx,by simp⟩
  · refine separates _ _ size (sorted_breakpoints pos) (z:=y+1) ?_ (Nat.lt_succ_self _) edge
    apply List.mem_mergeSort.mpr
    exact List.mem_flatMap.mpr ⟨y,hy,by simp⟩

/-- The inventory may include every disabled basis slot. We require only
the inclusion of each live scarce endpoint, not compressed free-role ranks. -/
structure Positions (rank : Node → Nat) (row : Bool → Nat → List Nat) (r : Nat) where
  slots : List Nat
  sparse : slots.length ≤ 2*r
  left : ∀ s t, t ∈ row false s → rank (.source false s) ∈ slots
  right : ∀ s t, t ∈ row true s → rank (.target true t) ∈ slots

theorem Positions.separate {r : Nat} {rank : Node → Nat} {row : Bool → Nat → List Nat}
    (P : Positions rank row r) (i : Bool) (s t : Nat) (h : t ∈ row i s)
    (edge : rank (.target i t) < rank (.source i s)) :
    path (rank (.source i s)) (hierarchy P.slots) ≠
      path (rank (.target i t)) (hierarchy P.slots) := by
  apply separates_heavy _ edge
  cases i with
  | false => exact Or.inl (P.left _ _ h)
  | true => exact Or.inr (P.right _ _ h)

structure Atoms (g : DAG) (r : Nat) where
  high : Positions g.hRank g.highRow r
  low : Positions g.lRank g.lowRow r

variable {g : DAG} {r : Nat} (A : Atoms g r)

def Atoms.upper := hierarchy A.high.slots
def Atoms.lower := hierarchy A.low.slots

theorem Atoms.size :
    cuts A.upper + cuts A.lower ≤ 8*r ∧
    max (height A.upper) (height A.lower) ≤ r.log2+3 := by
  constructor
  · unfold Atoms.upper Atoms.lower
    rw [hierarchy_count, hierarchy_count]
    have := A.high.sparse
    have := A.low.sparse
    omega
  · exact Nat.max_le.mpr ⟨hierarchy_height _ A.high.sparse, hierarchy_height _ A.low.sparse⟩

theorem Atoms.no_high_exchange (i : Bool) (s t : Nat)
    (same : path (g.hRank (.source i s)) A.upper = path (g.hRank (.target i t)) A.upper) :
    t ∉ g.highRow i s := by
  intro h
  have e := g.hDecrease (.source i s) (.target i t)
    (by simp [Graph.highChildren, h])
  exact A.high.separate _ _ _ h e same

theorem Atoms.no_low_exchange (i : Bool) (s t : Nat)
    (same : path (g.lRank (.source i s)) A.lower = path (g.lRank (.target i t)) A.lower) :
    t ∉ g.lowRow i s := by
  intro h
  have e := g.lDecrease (.source i s) (.target i t)
    (by simp [Graph.lowChildren, h])
  exact A.low.separate _ _ _ h e same

theorem Atoms.exact (c : Budget) (seeds : List Seed) (hs ls : Seen) :
    recursiveEpoch A.upper A.lower c g seeds hs ls = commit c (reference g seeds hs ls) :=
  recursive_exact _ _ _ _ _ _ _

end WMI.Search.Geometry


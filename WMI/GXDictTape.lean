import WMI.GXRankCode

/-!
# A sorted short dictionary on flat memory

The distinct keys carried below are **biased quotient words**, not
prices truncated to a few bits. Only keys from basic columns and their
predecessors enter this table. The physical array starts empty and
receives one in-place insertion per key; equality never allocates a cell.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM

variable {b p n x y : ℕ} {s t : State b} {xs ys : List ℕ}

def Words (s : State b) (p : ℕ) (xs : List ℕ) : Prop :=
  ∀ i z, xs[i]? = some z → z < 2^b ∧ s.mem (word b (p+i)) = word b z

def Frame (s t : State b) (p n : ℕ) : Prop :=
  ∀ z, z.val < p ∨ p+n ≤ z.val → t.mem z = s.mem z

theorem Words.nil (s : State b) (p : ℕ) : Words s p [] := by
  intro i z h; simp at h

theorem Words.cons (hx : x < 2^b) (e : s.mem (word b p) = word b x)
    (h : Words s (p+1) xs) : Words s p (x::xs) := by
  intro i z he
  cases i with
  | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at he;subst z;exact ⟨hx,e⟩
  | succ j =>
    rw [show p+j.succ = p+1+j by omega]
    exact h j z he

theorem Words.head (h : Words s p (x::xs)) : x < 2^b ∧ s.mem (word b p) = word b x :=
  h 0 x rfl

theorem Words.tail (h : Words s p (x::xs)) : Words s (p+1) xs := by
  intro i z he
  rw [show p+1+i = p+i.succ by omega]; exact h i.succ z he

theorem Words.keep (h : Words s p xs) (hu : p+xs.length < 2^b)
    (f : ∀ z, p ≤ z.val → z.val < p+xs.length → t.mem z = s.mem z) : Words t p xs := by
  intro i z he
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  rw [f _ (by rw [word_exact (by omega : p+i < 2^b)];omega)
    (by rw [word_exact (by omega : p+i < 2^b)];omega)]
  exact h _ _ he

theorem Words.split (h : Words s p (xs ++ ys)) :
    Words s p xs ∧ Words s (p+xs.length) ys := by
  constructor
  · intro i z he
    have hi := (List.getElem?_eq_some_iff.mp he).choose
    exact h i z (by rw [List.getElem?_append_left hi,he])
  · intro i z he
    rw [Nat.add_assoc]
    exact h _ z (by rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,he])

def slide (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x=y then y::ys else min x y :: slide (max x y) ys

theorem slide_span (x : ℕ) (xs : List ℕ) :
    xs.length ≤ (slide x xs).length ∧ (slide x xs).length ≤ xs.length+1 := by
  induction xs generalizing x with
  | nil => simp [slide]
  | cons y ys ih =>
    rw [slide]
    have := ih (max x y)
    split <;> simp only [List.length_cons] <;> omega

theorem slide_mem (x y : ℕ) (xs : List ℕ) : y ∈ slide x xs ↔ y=x ∨ y ∈ xs := by
  induction xs generalizing x with
  | nil => simp [slide]
  | cons z zs ih =>
    rw [slide]
    rcases lt_trichotomy x z with h|h|h
    · rw [ite_eq_right h.ne,min_eq_left h.le,max_eq_right h.le]
      simp only [List.mem_cons,ih]
    · subst z; simp
    · rw [ite_eq_right h.ne',min_eq_right h.le,max_eq_left h.le]
      simp only [List.mem_cons,ih];tauto

theorem slide_sort (x : ℕ) (h : xs.Pairwise (· < ·)) : (slide x xs).Pairwise (· < ·) := by
  induction xs generalizing x with
  | nil => simp [slide]
  | cons y ys ih =>
    rw [slide]
    split
    · exact h
    · obtain ⟨left,right⟩ := List.pairwise_cons.mp h
      refine List.pairwise_cons.mpr ⟨?_,ih _ right⟩
      intro z hz
      rcases (slide_mem _ _ _).mp hz with hz|hz
      · omega
      · have := left z hz;omega

end WMI.GX.Net.Physical.Book.Link.Build

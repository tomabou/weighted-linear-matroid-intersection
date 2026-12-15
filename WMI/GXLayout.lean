import WMI.GXStack
import WMI.GXBudget

/-!
# Permanent slots through an entire successful path

After Double, every permanent label is in the free region. Each pivot
swaps a basic and a free slot, preserving a permutation of the labels.
A retired singleton in a free slot is a shadow label, never an extra
ordinary column. The transposed side uses the same concrete dictionary
formula. All pivots in an ordered path are justified by the current
coordinates before their execution.
-/
namespace WMI.GX

variable {E K F : Type} [Field K] {r : ℕ}

/-- F indexes free slots; E is the complete set of labels including
parallel copies. -/
structure Layout (E F K : Type) (r : ℕ) where
  labels : (Fin r ⊕ F) ≃ E
  A : Matrix (Fin r) E K

namespace Layout

def basic (z : Layout E F K r) (i : Fin r) := z.labels (.inl i)
def free (z : Layout E F K r) (j : F) := z.labels (.inr j)

def Represents (z : Layout E F K r) (D : Matrix (Fin r) E K) : Prop :=
  Dictionary D z.basic z.A

def grid (z : Layout E F K r) := z.A.submatrix id z.free

def initial (A : Matrix (Fin r) F K) : Layout (F ⊕ Fin r) F K r :=
  ⟨Equiv.sumComm _ _,pad A⟩

theorem initial_rep {D A : Matrix (Fin r) F K} {b : Fin r → F}
    (h : Dictionary D b A) : (initial A).Represents (copyCols D b) := h.double

theorem initial_grid (A : Matrix (Fin r) F K) : (initial A).grid = A := rfl

omit [Field K] in
theorem disjoint (z : Layout E F K r) (i : Fin r) (j : F) : z.basic i ≠ z.free j := by
  intro he
  have := z.labels.injective he
  cases this

variable [DecidableEq F] {z : Layout E F K r} {D : Matrix (Fin r) E K}

def swap (z : Layout E F K r) (i : Fin r) (j : F) : Layout E F K r :=
  ⟨(Equiv.swap (.inl i) (.inr j)).trans z.labels,pivot z.A i (z.free j)⟩

theorem swap_basic (z : Layout E F K r) (i : Fin r) (j : F) :
    (z.swap i j).basic = Function.update z.basic i (z.free j) := by
  funext t
  by_cases ht : t = i
  · subst t
    simp [swap,basic,free]
  · rw [Function.update_of_ne ht]
    simp [swap,basic,Equiv.swap_apply_def,ht]

theorem swap_free (z : Layout E F K r) (i : Fin r) (j : F) :
    (z.swap i j).free = Function.update z.free j (z.basic i) := by
  funext t
  by_cases ht : t = j
  · subst t
    simp [swap,basic,free]
  · rw [Function.update_of_ne ht]
    simp [swap,free,Equiv.swap_apply_def,ht]

theorem Represents.swap {i : Fin r} {j : F} (h : z.Represents D) (ha : z.grid i j ≠ 0) :
    (z.swap i j).Represents D ∧
    (z.swap i j).grid = slotPivot false z.grid i j ∧
    (z.swap i j).grid.transpose = slotPivot true z.grid.transpose j i := by
  have hd : Dictionary D z.basic z.A := h
  refine ⟨?_,?_,?_⟩
  · rw [Represents, swap_basic]
    exact hd.exchange ha
  · rw [grid,swap_free]
    exact hd.left_slots z.free i j ha
  · rw [grid,swap_free]
    exact hd.right_slots z.free i j ha

def applyLeft (z : Layout E F K r) (ms : List (Table.Move (Fin r) F)) :=
  ms.foldl (fun u m => u.swap m.g m.h) z

def applyRight (z : Layout E F K r) (ms : List (Table.Move F (Fin r))) :=
  ms.foldl (fun u m => u.swap m.h m.g) z

variable [DecidableEq K]

theorem replay_left {ms : List (Table.Move (Fin r) F)}
    {d : Table (Fin r) F K} {used : F → Bool}
    (hz : z.Represents D) (ha : d.a = z.grid) (h : d.Front ms used) :
    (z.applyLeft ms).Represents D ∧
      ∃ d', d.replay false ms = some d' ∧ d'.a = (z.applyLeft ms).grid ∧
        d'.Front [] used ∧ (∀ s, d.Dark s → d'.Dark s) := by
  induction ms generalizing z d with
  | nil => exact ⟨hz,d,rfl,ha,h,fun _ hh => hh⟩
  | cons m ms ih =>
    have hp := h.plan.1 m (by simp)
    have hn := hp.tight.1
    rw [ha] at hn
    obtain ⟨hz',hx,_⟩ := hz.swap hn
    have hh : (d.flip false m.g m.h m.level).a = (z.swap m.g m.h).grid := by
      rw [hx]
      simp only [Table.flip,ha]
    obtain ⟨hu,d',hr,hd,hf,hk⟩ := ih hz' hh (h.tail false)
    refine ⟨hu,d',?_,hd,hf,fun u hh => hk u (hh.flip h.valid hp false)⟩
    rw [Table.replay,ite_eq_right (not_or.mpr ⟨hp.tight.1,not_not.mpr hp.tight.2⟩)]
    exact hr

theorem replay_right {ms : List (Table.Move F (Fin r))}
    {d : Table F (Fin r) K} {used : Fin r → Bool}
    (hz : z.Represents D) (ha : d.a = z.grid.transpose) (h : d.Front ms used) :
    (z.applyRight ms).Represents D ∧
      ∃ d', d.replay true ms = some d' ∧ d'.a = (z.applyRight ms).grid.transpose ∧
        d'.Front [] used ∧ (∀ s, d.Dark s → d'.Dark s) := by
  induction ms generalizing z d with
  | nil => exact ⟨hz,d,rfl,ha,h,fun _ hh => hh⟩
  | cons m ms ih =>
    have hp := h.plan.1 m (by simp)
    have hn := hp.tight.1
    rw [ha] at hn
    have hn' : z.grid m.h m.g ≠ 0 := hn
    obtain ⟨hz',_,hx⟩ := hz.swap hn'
    have hh : (d.flip true m.g m.h m.level).a = (z.swap m.h m.g).grid.transpose := by
      rw [hx]
      simp only [Table.flip,ha]
    obtain ⟨hu,d',hr,hd,hf,hk⟩ := ih hz' hh (h.tail true)
    refine ⟨hu,d',?_,hd,hf,fun u hh => hk u (hh.flip h.valid hp true)⟩
    rw [Table.replay,ite_eq_right (not_or.mpr ⟨hp.tight.1,not_not.mpr hp.tight.2⟩)]
    exact hr

section Live

omit [DecidableEq F] [DecidableEq K]

variable {a : Layout (E ⊕ Fin r) F K r} {M : Matrix (Fin r) (E ⊕ Fin r) K}
variable {x : E ⊕ Fin r → ℤ}

theorem left_live {d : Table (Fin r) F K}
    (hz : a.Represents M) (ha : d.a = a.grid) (hv : d.Valid)
    (hs : ∀ i, (d.src i).p = x (a.basic i))
    (hf : ∀ j e, a.free j = .inl e → (d.tgt j).p = x (.inl e)) :
    LiveDominates a.A a.basic x := by
  apply Dictionary.live_dom hz
  intro i e he hn
  obtain ⟨u,hu⟩ := a.labels.surjective (.inl e)
  cases u with
  | inl t => exact False.elim (he t hu)
  | inr j =>
    have h₀ : d.a i j ≠ 0 := by
      rw [ha]
      change a.A i (a.free j) ≠ 0
      rw [show a.free j = .inl e from hu]
      exact hn
    have hp := (hv _ _ h₀).1
    rw [hs,hf _ _ hu] at hp
    exact hp

theorem right_live {d : Table F (Fin r) K}
    (hz : a.Represents M) (ha : d.a = a.grid.transpose) (hv : d.Valid)
    (ht : ∀ i, (d.tgt i).p = -x (a.basic i))
    (hf : ∀ j e, a.free j = .inl e → (d.src j).p = -x (.inl e)) :
    LiveDominates a.A a.basic x := by
  apply Dictionary.live_dom hz
  intro i e he hn
  obtain ⟨u,hu⟩ := a.labels.surjective (.inl e)
  cases u with
  | inl t => exact False.elim (he t hu)
  | inr j =>
    have h₀ : d.a j i ≠ 0 := by
      rw [ha]
      change a.A i (a.free j) ≠ 0
      rw [show a.free j = .inl e from hu]
      exact hn
    have hp := (hv _ _ h₀).1
    rw [ht,hf _ _ hu] at hp
    exact neg_le_neg_iff.mp hp

/-- The "exhausted" input to Hungarian search is the direct consequence
of dark surviving roots. Basic permanent columns cannot be incident to a
singleton slot, by the identity-column property. -/
theorem exhausted {d : Table (Fin r) F K}
    (hz : a.Represents M) (ha : d.a = a.grid) (hv : d.Valid)
    (hs : ∀ i, (d.src i).p = x (a.basic i))
    (hf : ∀ j e, a.free j = .inl e → (d.tgt j).p = x (.inl e))
    (hd : ∀ i k, a.basic i = .inr k → d.Dark i) :
    ∀ i k e, a.basic i = .inr k → a.A i (.inl e) ≠ 0 → x (.inl e) < x (.inr k) := by
  intro i k e hi hn
  have hle := left_live hz ha hv hs hf i e hn
  rw [hi] at hle
  refine lt_of_le_of_ne hle ?_
  intro he
  obtain ⟨u,hu⟩ := a.labels.surjective (.inl e)
  cases u with
  | inl t =>
    have hne : i ≠ t := by
      intro he'
      subst t
      have hh := hi.symm.trans hu
      cases hh
    have hb : a.basic t = .inl e := hu
    rw [← hb] at hn
    exact hn (((show Dictionary M a.basic a.A from hz).basic_entry i t).trans (ite_eq_right hne))
  | inr j =>
    apply hd i k hi j
    refine ⟨?_,?_⟩
    · rw [ha]
      change a.A i (a.free j) ≠ 0
      rw [show a.free j = .inl e from hu]
      exact hn
    · rw [hs,hf _ _ hu,hi,he]

end Live
end Layout
end WMI.GX


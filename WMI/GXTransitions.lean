import WMI.GXPivot

/-!
# Ordered exchange invariants of an Augment Step

The source/target slot matrices below are restricted views of the actual
all-column dictionary. Left exchanges use its natural orientation; right
exchanges use its transpose. A swapped-out singleton may be discarded
after the transition, since the corresponding incident constraints are
then vacuous.
-/

namespace WMI.GX

variable {S T K : Type} [Field K]

/-- Prices are signed: x on the left, -x on the right. -/
structure Key where
  p : ℤ
  t : ℕ
  edited : Bool

def Ordered (s f : Key) : Prop :=
  f.p ≤ s.p ∧ (s.p = f.p → f.t ≤ s.t ∧ (s.edited = false → f.edited = false))

theorem Ordered.trans {a b c : Key} (hab : Ordered a b) (hbc : Ordered b c) :
    Ordered a c := by
  obtain ⟨h₁,h₂⟩ := hab
  obtain ⟨h₃,h₄⟩ := hbc
  refine ⟨h₃.trans h₁, fun he => ?_⟩
  obtain ⟨ht,hx⟩ := h₂ (by omega)
  obtain ⟨hu,hy⟩ := h₄ (by omega)
  exact ⟨hu.trans ht, hy ∘ hx⟩

def Key.retire (v : Key) (l : ℕ) : Key := ⟨v.p - 1, l, true⟩

/-- Scan editing an ineligible target, or the target end of Dead-end,
destroys every tight incoming arc. -/
theorem Ordered.retire_target {s f : Key} (h : Ordered s f) (l : ℕ) :
    Ordered s (f.retire l) ∧ (f.retire l).p < s.p := by
  have := h.1
  simp only [Ordered, Key.retire]
  refine ⟨⟨by omega, fun he => False.elim (by omega)⟩, by omega⟩

/-- At a failed source all remaining tight targets would be consumed.
A consumed target still present is edited or higher on the stack. -/
theorem Ordered.failed {s f : Key} (h : Ordered s f) (hs : s.edited = false)
    (hex : s.p = f.p → f.edited = true ∨ s.t < f.t) : f.p < s.p := by
  obtain ⟨hp,hv⟩ := h
  by_contra hn
  have he : s.p = f.p := by omega
  rcases hex he with he'|hl
  · have := (hv he).2 hs
    simp [he'] at this
  · exact (not_lt_of_ge (hv he).1) hl

theorem Ordered.retire_source {s f : Key} {top : ℕ} (h : Ordered s f)
    (hs : s.edited = false) (hex : s.p = f.p → f.edited = true ∨ s.t < f.t)
    (htop : f.t ≤ top) : Ordered (s.retire top) f := by
  have := h.failed hs hex
  exact ⟨by simp only [Key.retire]; omega, fun _ => ⟨htop, by simp [Key.retire]⟩⟩

/-- Exact slot formula, including the previously basic label that now
occupies the pivot's target slot. The sign on the two exceptional axes
depends on orientation. -/
def slotPivot [DecidableEq S] [DecidableEq T] (right : Bool)
    (A : Matrix S T K) (g : S) (h : T) : Matrix S T K :=
  Matrix.of fun s f =>
    if s = g then
      if f = h then 1 / A g h
      else if right then -(A g f / A g h) else A g f / A g h
    else if f = h then
      if right then A s h / A g h else -(A s h / A g h)
    else A s f - A s h * A g f / A g h

section Bridge

variable {E : Type} {r : ℕ} {D A : Matrix (Fin r) E K} {b : Fin r → E}

theorem Dictionary.left_slots [DecidableEq T] (hd : Dictionary D b A)
    (free : T → E) (i : Fin r) (j : T) (ha : A i (free j) ≠ 0) :
    (pivot A i (free j)).submatrix id (Function.update free j (b i)) =
      slotPivot false (A.submatrix id free) i j := by
  ext s f
  simp only [Matrix.submatrix_apply, id_eq, slotPivot, Matrix.of_apply, Bool.false_eq_true,
    ite_false]
  by_cases hs : s = i
  · subst s
    rw [pivot_row ha]
    by_cases hf : f = j
    · subst f
      simp [hd.basic_entry]
    · simp [hf, Function.update_of_ne]
  · rw [pivot_other hs]
    by_cases hf : f = j
    · subst f
      simp [hd.basic_entry, hs]
    · simp [hs, hf, Function.update_of_ne]

theorem slotPivot_transpose [DecidableEq S] [DecidableEq T]
    (M : Matrix S T K) (i : S) (j : T) :
    (slotPivot false M i j).transpose = slotPivot true M.transpose j i := by
  ext f s
  by_cases hs : s = i <;> by_cases hf : f = j <;>
    simp [slotPivot, hs, hf, mul_comm]

theorem Dictionary.right_slots [DecidableEq T] (hd : Dictionary D b A)
    (free : T → E) (i : Fin r) (j : T) (ha : A i (free j) ≠ 0) :
    ((pivot A i (free j)).submatrix id (Function.update free j (b i))).transpose =
      slotPivot true (A.submatrix id free).transpose j i := by
  rw [hd.left_slots free i j ha, slotPivot_transpose]

end Bridge

structure Table (S T K : Type) where
  a : Matrix S T K
  src : S → Key
  tgt : T → Key

namespace Table

def Valid (d : Table S T K) : Prop :=
  ∀ s f, d.a s f ≠ 0 → Ordered (d.src s) (d.tgt f)

def Tight (d : Table S T K) (g : S) (h : T) : Prop :=
  d.a g h ≠ 0 ∧ (d.src g).p = (d.tgt h).p

structure Chosen (d : Table S T K) (g : S) (h : T) : Prop where
  live : (d.src g).edited = false
  tight : d.Tight g h
  highest : ∀ f, d.Tight g f → (d.tgt f).t ≤ (d.tgt h).t

variable {d : Table S T K} {g s : S} {h f : T}

/-- Only unconsumed alternatives are compared by the search. This is
sufficient: earlier consumed alternatives are edited or above the source. -/
theorem choose (hd : d.Valid) (used : T → Bool)
    (hl : (d.src g).edited = false) (ht : d.Tight g h)
    (hcons : ∀ f, used f = true → (d.tgt f).edited = true ∨ (d.src g).t < (d.tgt f).t)
    (hscan : ∀ f, used f = false → d.Tight g f → (d.tgt f).t ≤ (d.tgt h).t) :
    d.Chosen g h := by
  refine ⟨hl, ht, fun f hf => hscan f ?_ hf⟩
  cases hu : used f with
  | false => rfl
  | true =>
    have hc := (hd _ _ hf.1).failed hl (fun _ => hcons f hu)
    exact False.elim (hc.ne hf.2.symm)

theorem Chosen.row (hp : d.Chosen g h) (hd : d.Valid)
    (hn : d.a g f ≠ 0) : Ordered (d.tgt h) (d.tgt f) := by
  have ho := hd _ _ hn
  have he := hp.tight.2
  refine ⟨he ▸ ho.1, fun ht => ?_⟩
  have ht' := he.trans ht
  exact ⟨hp.highest f ⟨hn,ht'⟩, fun _ => (ho.2 ht').2 hp.live⟩

variable [DecidableEq S] [DecidableEq T]

/-- After the exchange, h is the new source. The old source becomes
the new target and loses one unit of signed price immediately. -/
def flip (d : Table S T K) (right : Bool) (g : S) (h : T) (l : ℕ) : Table S T K :=
  ⟨slotPivot right d.a g h, Function.update d.src g (d.tgt h),
    Function.update d.tgt h ((d.src g).retire l)⟩

theorem Chosen.flip_valid (hp : d.Chosen g h) (hd : d.Valid)
    (right : Bool) (l : ℕ) : (d.flip right g h l).Valid := by
  intro s f hn
  have he := hp.tight.2
  simp only [flip, slotPivot, Matrix.of_apply] at hn ⊢
  by_cases hs : s = g
  · subst s
    rw [Function.update_self]
    by_cases hf : f = h
    · subst f
      rw [Function.update_self]
      exact ⟨by simp [Key.retire,he], fun h₁ => False.elim (by simp [Key.retire,he] at h₁; omega)⟩
    · rw [Function.update_of_ne hf]
      apply hp.row hd
      intro hn'
      simp [hf, hn'] at hn
  · rw [Function.update_of_ne hs]
    by_cases hf : f = h
    · subst f
      rw [Function.update_self]
      have ha : d.a s h ≠ 0 := by
        intro hn'
        simp [hs, hn'] at hn
      have hb := (hd _ _ ha).1
      simp only [Ordered, Key.retire]
      exact ⟨by omega, fun h₁ => False.elim (by omega)⟩
    · rw [Function.update_of_ne hf]
      by_cases hsf : d.a s f = 0
      · have hsh : d.a s h ≠ 0 := by
          intro hn'
          simp [hs, hf, hsf, hn'] at hn
        have hgf : d.a g f ≠ 0 := by
          intro hn'
          simp [hs, hf, hsf, hn'] at hn
        exact (hd _ _ hsh).trans (hp.row hd hgf)
      · exact hd _ _ hsf

/-- A later source strictly below h retains all of its tight choices
(and no others). In particular no nonzero path pivot disappears. -/
theorem Chosen.later_tight (hp : d.Chosen g h) (hd : d.Valid)
    (hs : (d.src s).t < (d.tgt h).t) (right : Bool) (l : ℕ) (f : T) :
    (d.flip right g h l).Tight s f ↔ d.Tight s f := by
  have hgh := (hd _ _ hp.tight.1).2 hp.tight.2
  have hsg : s ≠ g := by
    intro h
    subst s
    omega
  have he := hp.tight.2
  simp only [Tight, flip, slotPivot, Matrix.of_apply, ite_eq_right hsg,
    Function.update_of_ne hsg]
  by_cases hf : f = h
  · subst f
    rw [Function.update_self]
    constructor
    · rintro ⟨hn, ht⟩
      have hsh : d.a s h ≠ 0 := by
        intro hzero
        simp [hzero] at hn
      have hb := (hd _ _ hsh).1
      simp only [Key.retire] at ht
      omega
    · rintro ⟨hn, ht⟩
      exact False.elim ((not_lt_of_ge ((hd _ _ hn).2 ht).1) hs)
  · rw [Function.update_of_ne hf, ite_eq_right hf]
    by_cases ht : (d.src s).p = (d.tgt f).p
    · have hz : d.a s h = 0 ∨ d.a g f = 0 := by
        by_cases hsh : d.a s h = 0
        · exact Or.inl hsh
        · refine Or.inr ?_
          by_contra hgf
          have hu := hd _ _ hsh
          have hv := hd _ _ hgf
          have heq : (d.src s).p = (d.tgt h).p := by
            have := hu.1
            have := hv.1
            omega
          exact (not_lt_of_ge (hu.2 heq).1) hs
      rcases hz with hz|hz <;> simp [hz]
    · simp [ht]

theorem Chosen.later (hp : d.Chosen g h) (hd : d.Valid) (hq : d.Chosen s f)
    (hs : (d.src s).t < (d.tgt h).t) (right : Bool) (l : ℕ) :
    (d.flip right g h l).Chosen s f := by
  have hgh := ((hd _ _ hp.tight.1).2 hp.tight.2).1
  have hsf := ((hd _ _ hq.tight.1).2 hq.tight.2).1
  have hsg : s ≠ g := fun he => by subst s; omega
  have hfh : f ≠ h := fun he => by subst f; omega
  refine ⟨?_, (hp.later_tight hd hs right l f).mpr hq.tight, ?_⟩
  · simp [flip, Function.update_of_ne hsg, hq.live]
  · intro u hu
    have hu' := (hp.later_tight hd hs right l u).mp hu
    have huf := hq.highest u hu'
    have huh : u ≠ h := fun he => by subst u; omega
    simp only [flip, Function.update_of_ne huh, Function.update_of_ne hfh]
    exact huf

/-- One side's projection of the path. The level stored with a move is
the newly assigned mate level plus one. The proof works for any levels. -/
structure Move (S T : Type) where
  g : S
  h : T
  level : ℕ

def Plan (d : Table S T K) (ms : List (Move S T)) : Prop :=
  (∀ m ∈ ms, d.Chosen m.g m.h) ∧
    ms.Pairwise (fun u v => (d.src v.g).t < (d.tgt u.h).t)

/-- Strict order on later path exchanges is enough, with no extra
nonsingularity assumption on a batch or any of its prefixes. -/
theorem Plan.tail {ms : List (Move S T)} {m : Move S T} (hp : d.Plan (m :: ms))
    (hd : d.Valid) (right : Bool) :
    (d.flip right m.g m.h m.level).Plan ms := by
  have h₀ := hp.1 m (by simp)
  obtain ⟨hl,hw⟩ := List.pairwise_cons.mp hp.2
  have hh := ((hd _ _ h₀.tight.1).2 h₀.tight.2).1
  refine ⟨fun v hv => h₀.later hd (hp.1 v (by simp [hv])) (hl v hv) right m.level, ?_⟩
  apply List.Pairwise.imp_of_mem _ hw
  intro u v hu hv hlt
  have hqu := hp.1 u (by simp [hu])
  have htu := ((hd _ _ hqu.tight.1).2 hqu.tight.2).1
  have h₁ := hl u hu
  have h₂ := hl v hv
  have hn : v.g ≠ m.g := by
    intro he
    rw [he] at h₂
    omega
  have hm : u.h ≠ m.h := by
    intro he
    rw [he] at htu
    omega
  simp only [flip, Function.update_of_ne hn, Function.update_of_ne hm]
  exact hlt

def replay [DecidableEq K] (right : Bool) (d : Table S T K) :
    List (Move S T) → Option (Table S T K)
  | [] => some d
  | m :: ms =>
    if d.a m.g m.h = 0 ∨ (d.src m.g).p ≠ (d.tgt m.h).p then none
    else replay right (d.flip right m.g m.h m.level) ms

theorem Plan.replay_valid [DecidableEq K] {ms : List (Move S T)}
    (hp : d.Plan ms) (hd : d.Valid) (right : Bool) :
    ∃ d', d.replay right ms = some d' ∧ d'.Valid := by
  induction ms generalizing d with
  | nil => exact ⟨d,rfl,hd⟩
  | cons m ms ih =>
    have h₀ := hp.1 m (by simp)
    rw [replay, ite_eq_right (not_or.mpr ⟨h₀.tight.1, not_not.mpr h₀.tight.2⟩)]
    exact ih (hp.tail hd right) (h₀.flip_valid hd right m.level)

end Table
end WMI.GX


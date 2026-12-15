import WMI.GXAdvance

/-!
# Signed price transport under concrete slot swaps

Each endpoint starts as a source or target. Along a valid path the
chosen source slots are distinct. A target which started as a source
has already been retired, so an unedited source cannot choose it.
Consequently the signed price has lost exactly one unit precisely at
final targets that started as sources. We track only the observed
labels; the old prices of discarded singleton copies need not be known.
-/
namespace WMI.GX

variable {S T E K : Type} [Field K]
structure Tags (S T E : Type) where
  src : S → E
  tgt : T → E

namespace Tags
variable {d : Table S T K} {u : Tags S T E}
variable {watch orig : E → Prop} {price : E → ℤ}

structure View (u : Tags S T E) (d : Table S T K) (watch orig : E → Prop)
    (price : E → ℤ) : Prop where
  source : ∀ i, watch (u.src i) → (d.src i).p = price (u.src i)
  target : ∀ j, watch (u.tgt j) →
    (orig (u.tgt j) → (d.tgt j).p = price (u.tgt j) - 1) ∧
    (¬ orig (u.tgt j) → (d.tgt j).p = price (u.tgt j))
  retired : ∀ j, orig (u.tgt j) → (d.tgt j).edited = true

variable [DecidableEq S] [DecidableEq T]

def swap (u : Tags S T E) (m : Table.Move S T) : Tags S T E :=
  ⟨Function.update u.src m.g (u.tgt m.h), Function.update u.tgt m.h (u.src m.g)⟩

def run (u : Tags S T E) (ms : List (Table.Move S T)) := ms.foldl swap u

theorem View.swap (h : u.View d watch orig price)
    {m : Table.Move S T} (hd : d.Valid) (hp : d.Chosen m.g m.h)
    (hs : orig (u.src m.g)) (right : Bool) :
    (u.swap m).View (d.flip right m.g m.h m.level) watch orig price := by
  have ht : ¬ orig (u.tgt m.h) := by
    intro hu
    have he := ((hd _ _ hp.tight.1).2 hp.tight.2).2 hp.live
    rw [h.retired _ hu] at he
    cases he
  constructor
  · intro i
    by_cases hi : i = m.g
    · subst i
      simp only [Tags.swap,Table.flip,Function.update_self]
      exact fun hw => (h.target _ hw).2 ht
    · simp only [Tags.swap,Table.flip,Function.update_of_ne hi]
      exact h.source i
  · intro j
    by_cases hj : j = m.h
    · subst j
      simp only [Tags.swap,Table.flip,Function.update_self,Key.retire]
      exact fun hw => ⟨fun _ => congrArg (fun p : ℤ => p - 1) (h.source _ hw),
        fun hn => False.elim (hn hs)⟩
    · simp only [Tags.swap,Table.flip,Function.update_of_ne hj]
      exact h.target j
  · intro j
    by_cases hj : j = m.h
    · simp [Tags.swap,Table.flip,hj,Key.retire]
    · simp only [Tags.swap,Table.flip,Function.update_of_ne hj]
      exact h.retired j

theorem View.replay [DecidableEq K] {ms : List (Table.Move S T)}
    {d' : Table S T K} {right : Bool}
    (h : u.View d watch orig price) (hd : d.Valid) (hp : d.Plan ms)
    (hs : ∀ m ∈ ms, orig (u.src m.g)) (hr : d.replay right ms = some d') :
    (u.run ms).View d' watch orig price := by
  induction ms generalizing u d with
  | nil => rw [Table.replay,Option.some.injEq] at hr; subst d'; exact h
  | cons m ms ih =>
    have h₀ := hp.1 m (by simp)
    have h₁ := h.swap hd h₀ (hs m (by simp)) right
    have h₂ := h₀.flip_valid hd right m.level
    have h₃ := hp.tail hd right
    rw [Table.replay, ite_eq_right (not_or.mpr ⟨h₀.tight.1,not_not.mpr h₀.tight.2⟩)] at hr
    refine ih h₁ h₂ h₃ ?_ hr
    intro q hq
    have ht := (List.pairwise_cons.mp hp.2).1 q hq
    have hmax := ((hd _ _ h₀.tight.1).2 h₀.tight.2).1
    have hn : q.g ≠ m.g := by intro he; rw [he] at ht; omega
    simp only [Tags.swap,Function.update_of_ne hn]
    exact hs q (List.mem_cons_of_mem _ hq)

end Tags

namespace Layout

variable {F : Type} {r : ℕ}
def leftTags (z : Layout E F K r) : Tags (Fin r) F E := ⟨z.basic,z.free⟩
def rightTags (z : Layout E F K r) : Tags F (Fin r) E := ⟨z.free,z.basic⟩

variable [DecidableEq F]

theorem left_tags (z : Layout E F K r) (ms : List (Table.Move (Fin r) F)) :
    z.leftTags.run ms = (z.applyLeft ms).leftTags := by
  induction ms generalizing z with
  | nil => rfl
  | cons m ms ih =>
    have he : z.leftTags.swap m = (z.swap m.g m.h).leftTags := by
      simp only [Tags.swap,leftTags,swap_basic,swap_free]
    change (z.leftTags.swap m).run ms = ((z.swap m.g m.h).applyLeft ms).leftTags
    rw [he,ih]

theorem right_tags (z : Layout E F K r) (ms : List (Table.Move F (Fin r))) :
    z.rightTags.run ms = (z.applyRight ms).rightTags := by
  induction ms generalizing z with
  | nil => rfl
  | cons m ms ih =>
    have he : z.rightTags.swap m = (z.swap m.h m.g).rightTags := by
      simp only [Tags.swap,rightTags,swap_basic,swap_free]
    change (z.rightTags.swap m).run ms = ((z.swap m.h m.g).applyRight ms).rightTags
    rw [he,ih]

section Prices

open Augment

variable {v : Layout (E ⊕ Fin r) F K r} {x : E ⊕ Fin r → ℤ}

/-- Include all ordinary labels and every originally present singleton,
but never read a deleted singleton's historic price. -/
def watch (v : Layout (E ⊕ Fin r) F K r) (e : E ⊕ Fin r) : Prop :=
  (∃ i, v.basic i = e) ∨ (∃ a, e = .inl a)

def wasBasic (v : Layout (E ⊕ Fin r) F K r) (e : E ⊕ Fin r) : Prop :=
  ∃ i, v.basic i = e

omit [DecidableEq F] [Field K] in
theorem free_ordinary {j : F} (h : v.watch (v.free j)) : ∃ a, v.free j = .inl a := by
  rcases h with ⟨i,hi⟩|hh
  · exact False.elim (v.disjoint i j hi)
  · exact hh

omit [DecidableEq F] [Field K] in
theorem left_orig {d : Table (Fin r) F K}
    (hb : ∀ i, (d.src i).p = x (v.basic i))
    (hf : ∀ j e, v.free j = .inl e → (d.tgt j).p = x (.inl e)) :
    v.leftTags.View d v.watch v.wasBasic x := by
  have hx (j : F) (h : v.wasBasic (v.free j)) : False := by
    obtain ⟨i,hi⟩ := h
    exact v.disjoint _ _ hi
  refine ⟨fun i _ => hb i,?_,fun j h => False.elim (hx j h)⟩
  intro j hw
  obtain ⟨a,ha⟩ := free_ordinary (v := v) (j := j) hw
  exact ⟨fun h => False.elim (hx j h),fun _ => (hf j a ha).trans (congrArg x ha.symm)⟩

omit [DecidableEq F] [Field K] in
theorem right_orig {d : Table F (Fin r) K}
    (hb : ∀ i, (d.tgt i).p = -x (v.basic i))
    (hf : ∀ j e, v.free j = .inl e → (d.src j).p = -x (.inl e)) :
    v.rightTags.View d v.watch (fun e => ¬v.wasBasic e) (fun e => -x e) := by
  refine ⟨?_,fun j _ => ⟨fun h => False.elim (h ⟨j,rfl⟩),fun _ => hb j⟩,
    fun j h => False.elim (h ⟨j,rfl⟩)⟩
  intro j hw
  obtain ⟨a,ha⟩ := free_ordinary (v := v) (j := j) hw
  exact (hf j a ha).trans (congrArg (fun e => -x e) ha.symm)

variable [DecidableEq K] [DecidableEq E]

theorem left_transport {d d' : Table (Fin r) F K} {ms : List (Table.Move (Fin r) F)}
    (hb : ∀ i, (d.src i).p = x (v.basic i))
    (hf : ∀ j e, v.free j = .inl e → (d.tgt j).p = x (.inl e))
    (hd : d.Valid) (hp : d.Plan ms) (hr : d.replay false ms = some d')
    (hs : ∀ i k, (v.applyLeft ms).basic i = .inr k → v.basic i = .inr k) :
    let z := v.applyLeft ms
    (∀ i, (d'.src i).p = afterLeft v.basic z.basic x (z.basic i)) ∧
    (∀ j e, z.free j = .inl e → (d'.tgt j).p = afterLeft v.basic z.basic x (.inl e)) := by
  have h := (left_orig hb hf).replay hd hp (fun m _ => ⟨m.g,rfl⟩) hr
  rw [left_tags] at h
  let z := v.applyLeft ms
  constructor
  · intro i
    change (d'.src i).p = afterLeft v.basic z.basic x (z.basic i)
    have hw : v.watch (z.basic i) := by
      cases he : z.basic i with
      | inr k => exact .inl ⟨i,hs i k he⟩
      | inl e => exact .inr ⟨e,rfl⟩
    have hh : (d'.src i).p = x (z.basic i) := h.source i hw
    rw [hh]
    cases he : z.basic i with
    | inr => rfl
    | inl e => simp [afterLeft,show Contains z.basic e from ⟨i,he⟩]
  · intro j e he
    have ht := h.target j (.inr ⟨e,he⟩)
    change z.free j = .inl e at he
    change (v.wasBasic (z.free j) → (d'.tgt j).p = x (z.free j) - 1) ∧
      (¬ v.wasBasic (z.free j) → (d'.tgt j).p = x (z.free j)) at ht
    rw [he] at ht
    have hn : ¬Contains z.basic e := by
      rintro ⟨i,hi⟩
      exact z.disjoint i j (hi.trans he.symm)
    change _ = afterLeft v.basic z.basic x (.inl e)
    by_cases hu : Contains v.basic e
    · simpa [afterLeft,hu,hn] using ht.1 hu
    · simpa [afterLeft,hu] using ht.2 hu

theorem right_transport {d d' : Table F (Fin r) K} {ms : List (Table.Move F (Fin r))}
    (hb : ∀ i, (d.tgt i).p = -x (v.basic i))
    (hf : ∀ j e, v.free j = .inl e → (d.src j).p = -x (.inl e))
    (hd : d.Valid) (hp : d.Plan ms) (hr : d.replay true ms = some d')
    (hs : ∀ i k, (v.applyRight ms).basic i = .inr k → v.basic i = .inr k) :
    let z := v.applyRight ms
    (∀ i, (d'.tgt i).p = -afterRight v.basic z.basic x (z.basic i)) ∧
    (∀ j e, z.free j = .inl e → (d'.src j).p = -afterRight v.basic z.basic x (.inl e)) := by
  have h := (right_orig hb hf).replay hd hp (fun m _ hq => by
    obtain ⟨i,hi⟩ := hq
    exact v.disjoint _ _ hi) hr
  rw [right_tags] at h
  let z := v.applyRight ms
  constructor
  · intro i
    change (d'.tgt i).p = -afterRight v.basic z.basic x (z.basic i)
    have hw : v.watch (z.basic i) := by
      cases he : z.basic i with
      | inr k => exact .inl ⟨i,hs i k he⟩
      | inl e => exact .inr ⟨e,rfl⟩
    have ht := h.target i hw
    change (¬v.wasBasic (z.basic i) → (d'.tgt i).p = -x (z.basic i) - 1) ∧
      (¬¬v.wasBasic (z.basic i) → (d'.tgt i).p = -x (z.basic i)) at ht
    cases he : z.basic i with
    | inr k =>
      rw [he] at ht
      exact ht.2 (not_not.mpr ⟨i,hs i k he⟩)
    | inl e =>
      rw [he] at ht
      have hc : Contains z.basic e := ⟨i,he⟩
      by_cases hu : Contains v.basic e
      · simpa [afterRight,hu] using ht.2 (not_not.mpr hu)
      · have hh := ht.1 hu
        simp only [afterRight,hu,not_false_eq_true,hc,and_self,ite_true]
        omega
  · intro j e he
    have hx : (d'.src j).p = -x (z.free j) := h.source j (.inr ⟨e,he⟩)
    change z.free j = .inl e at he
    have hn : ¬Contains z.basic e := by
      rintro ⟨i,hi⟩
      exact z.disjoint i j (hi.trans he.symm)
    change _ = -afterRight v.basic z.basic x (.inl e)
    simpa [afterRight,he,hn] using hx

end Prices

end Layout
end WMI.GX


import WMI.SearchSheet

/-!
# Completed-path priority transport

A disappearing left basic, including a retired singleton shadow, receives
the opposite priority plus one. A newly matched ordinary right endpoint
receives the left priority plus one. All other priorities are unchanged.
The map uses the same finite label decoder as the Hungarian update.
-/
namespace WMI.GX.Net.Priority
open Augment WMI.Search

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s u : c.At} {x y x' y' : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}

variable [DecidableEq E]

def completed (p : Priority E r) (labels : List E) (s u : c.At) : Priority E r where
  tag := p.tag
  inj := p.inj
  t i g :=
    match i, p.lookup labels g with
    | false, some z =>
      if (∃ j, s.b₀ j = z) ∧ ¬∃ j, u.b₀ j = z then p.t true g + 1 else p.t false g
    | true, some (.inl e) =>
      if ¬matched s e ∧ matched u e then p.t false g + 1 else p.t true g
    | _, _ => p.t i g

theorem completed_left (p : Priority E r) (hl : ∀ e, e ∈ labels) (s u : c.At)
    (z : E ⊕ Fin r) :
    (p.completed labels s u).t false (p.tag z) =
      if (∃ j, s.b₀ j = z) ∧ ¬∃ j, u.b₀ j = z then p.t true (p.tag z) + 1
      else p.t false (p.tag z) := by
  simp only [completed,p.lookup_tag hl]

theorem completed_right (p : Priority E r) (hl : ∀ e, e ∈ labels) (s u : c.At) (e : E) :
    (p.completed labels s u).t true (p.tag (.inl e)) =
      if ¬matched s e ∧ matched u e then p.t false (p.tag (.inl e)) + 1
      else p.t true (p.tag (.inl e)) := by
  simp only [completed,p.lookup_tag hl]

theorem completed_single (p : Priority E r) (hl : ∀ e, e ∈ labels) (s u : c.At) (j : Fin r) :
    (p.completed labels s u).t true (p.tag (.inr j)) = p.t true (p.tag (.inr j)) := by
  simp only [completed,p.lookup_tag hl]

theorem completed_bound (p : Priority E r) (hl : ∀ e, e ∈ labels) (s u : c.At)
    {top : ℕ} (bound : ∀ i z, p.t i (p.tag z) ≤ top) (i : Bool) (z : E ⊕ Fin r) :
    (p.completed labels s u).t i (p.tag z) ≤ top + 1 := by
  have := bound true z
  have := bound false z
  cases i with
  | false => rw [completed_left p hl]; split <;> omega
  | true =>
    cases z with
    | inl e => rw [completed_right p hl]; split <;> omega
    | inr j => rw [completed_single p hl]; omega

theorem completed_ordinary (p : Priority E r) (hl : ∀ e, e ∈ labels) (s u : c.At)
    (e : E) :
    (p.completed labels s u).t false (p.tag (.inl e)) =
      if matched s e ∧ ¬matched u e then p.t true (p.tag (.inl e)) + 1
      else p.t false (p.tag (.inl e)) :=
  completed_left p hl s u _

theorem completed_paired (ht : p.Valid s x y) (hl : ∀ e, e ∈ labels)
    (e : E) (hm : matched u e) :
    (p.completed labels s u).t false (p.tag (.inl e)) <
      (p.completed labels s u).t true (p.tag (.inl e)) := by
  rw [completed_ordinary p hl,completed_right p hl]
  by_cases h : matched s e
  · simpa [h,hm] using ht.paired e h
  · simp [h,hm]

theorem completed_free (ht : p.Valid s x y) (hl : ∀ e, e ∈ labels)
    (e : E) (hm : ¬matched u e) :
    (p.completed labels s u).t true (p.tag (.inl e)) <
      (p.completed labels s u).t false (p.tag (.inl e)) := by
  rw [completed_ordinary p hl,completed_right p hl]
  by_cases h : matched s e
  · simp [h,hm]
  · simpa [h,hm] using ht.free e h

variable {v₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {d₀ : Table (Fin r) F₀ K} {d₁ : Table F₁ (Fin r) K}

theorem completed_valid (ht : p.Valid s x y) (hl : ∀ e, e ∈ labels)
    (g : AtGrids u x' y' v₀ v₁ d₀ d₁) (hd₀ : d₀.Valid) (hd₁ : d₁.Valid)
    (ranked : Ranked (p.completed labels s u) v₀ v₁ d₀ d₁) :
    (p.completed labels s u).Valid u x' y' :=
  Ranked.valid g hd₀ hd₁ ranked (completed_paired ht hl) (completed_free ht hl)

theorem completed_pair_ok (ht : p.Valid s x y) (hl : ∀ e, e ∈ labels)
    (hp : Prices c u x' y' Δ) (e : E) (a b : Bool) :
    let p' := p.completed labels s u
    PairOK (decide (matched u e)) (c.w e)
      ⟨x' (.inl e),p'.t false (p.tag (.inl e)),a⟩
      ⟨-y' (.inl e),p'.t true (p.tag (.inl e)),b⟩ := by
  by_cases h : matched u e
  · have htime := completed_paired ht hl e h
    obtain ⟨i,hi⟩ := h
    simp [PairOK,show matched u e from ⟨i,hi⟩,hp.matched i e hi,htime]
  · simp [PairOK,h,hp.lower e,completed_free ht hl e h]

end WMI.GX.Net.Priority

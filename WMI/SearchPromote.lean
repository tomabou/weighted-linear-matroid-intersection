import WMI.GXCarry

/-!
# Restoring the label-level priorities after completion

The target side of a label is determined by the updated basis.
Carried clock equations therefore give both the ordinary keys and the
actual post-swap priority for every left shadow, including the new one.
-/
namespace WMI.GX.Net.Priority.Sheet
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s u : c.At}
variable {x y x' y' : Labels E r} {p : Priority E r} {Δ : ℕ}
variable [DecidableEq E]
variable (q : Sheet p s x y Δ F₀ F₁) {es : List Event}
variable {z₀ : Layout (E ⊕ Fin r) F₀ K r} {z₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {t₀ : Table (Fin r) F₀ K} {t₁ : Table F₁ (Fin r) K}
variable {used₀ : F₀ → Bool} {used₁ : Fin r → Bool}

theorem free_level (grid : AtGrids u x' y' z₀ z₁ t₀ t₁)
    (clock : q.clock₀ es t₀ used₀ z₀) (j : F₀) :
    (t₀.tgt j).t =
      ((p.editedPriority q.top es).completed q.labels s u).t false (p.tag (z₀.free j)) := by
  let pe := p.editedPriority q.top es
  change _ = (pe.completed q.labels s u).t false (pe.tag (z₀.free j))
  have inactive : ¬∃ i, u.b₀ i = z₀.free j := by
    rintro ⟨i,he⟩
    rw [←grid.left] at he
    exact z₀.disjoint i j he
  rw [completed_left pe q.hl]
  have h := clock.target j trivial
  split
  next hn => exact h.1 hn.1
  next hn => exact h.2 (fun hb => hn ⟨hb,inactive⟩)

theorem clock_ranked (grid : AtGrids u x' y' z₀ z₁ t₀ t₁)
    (clock₀ : q.clock₀ es t₀ used₀ z₀) (clock₁ : q.clock₁ es t₁ used₁ z₁)
    (survive : ∀ i k, z₁.basic i = .inr k → q.v₁.basic i = .inr k) :
    Ranked ((p.editedPriority q.top es).completed q.labels s u) z₀ z₁ t₀ t₁ := by
  let pe := p.editedPriority q.top es
  constructor
  · intro i
    change _ = (pe.completed q.labels s u).t false (pe.tag (z₀.basic i))
    have here : ∃ j, u.b₀ j = z₀.basic i := ⟨i,by rw [grid.left]⟩
    rw [completed_left pe q.hl,ite_eq_right (fun h => h.2 here)]
    exact clock₀.source i trivial
  · intro i
    change _ = (pe.completed q.labels s u).t true (pe.tag (z₁.basic i))
    cases he : z₁.basic i with
    | inr k =>
      rw [completed_single pe q.hl]
      have his := survive i k he
      have hold : ∃ j, s.b₁ j = z₁.basic i := ⟨i,by rwa [he,←q.grid.right]⟩
      have hw : q.v₁.watch (z₁.basic i) := .inl ⟨i,his.trans he.symm⟩
      rw [← he]
      exact (clock₁.target i hw).2 (not_not.mpr hold)
    | inl e =>
      rw [completed_right pe q.hl]
      have hm : matched u e := matched_right (i:=i) (by rwa [←grid.right])
      have hx := clock₁.target i (.inr ⟨e,he⟩)
      change ((¬∃ j, s.b₁ j = z₁.basic i) → (t₁.tgt i).t = pe.t false (pe.tag (z₁.basic i)) + 1) ∧
          (¬(¬∃ j, s.b₁ j = z₁.basic i) → (t₁.tgt i).t = pe.t true (pe.tag (z₁.basic i))) at hx
      rw [he] at hx
      by_cases ho : matched s e
      · rw [ite_eq_right (fun h => h.1 ho)]
        exact hx.2 (not_not.mpr ((contains_equiv s.aligned e).mp ho))
      · rw [ite_eq_left ⟨ho,hm⟩]
        exact hx.1 (fun h => ho ((contains_equiv s.aligned e).mpr h))
  · intro j e hj
    rw [← hj]
    exact q.free_level grid clock₀ j
  · intro j e hj
    change _ = (pe.completed q.labels s u).t true (pe.tag (.inl e))
    have hm := right_free grid.right hj
    rw [completed_right pe q.hl,ite_eq_right (fun h => hm h.2),← hj]
    exact clock₁.source j (.inr ⟨e,hj⟩)

variable [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]

theorem promoted {cap : ℕ} (hr : 0 < r) (run : q.phase cap es)
    (grid : AtGrids u x' y' z₀ z₁ t₀ t₁)
    (clock₀ : q.clock₀ es t₀ used₀ z₀) (clock₁ : q.clock₁ es t₁ used₁ z₁)
    (survive : ∀ i k, z₁.basic i = .inr k → q.v₁.basic i = .inr k)
    (hd₀ : t₀.Valid) (hd₁ : t₁.Valid) :
    Ranked ((p.editedPriority q.top es).completed q.labels s u) z₀ z₁ t₀ t₁ ∧
      ((p.editedPriority q.top es).completed q.labels s u).Valid u x' y' := by
  have rank := q.clock_ranked grid clock₀ clock₁ survive
  exact ⟨rank,completed_valid (q.edited_valid hr run) q.hl grid hd₀ hd₁ rank⟩

end WMI.GX.Net.Priority.Sheet

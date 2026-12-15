import WMI.GXCarry
import WMI.SearchMoves

/-!
# Preserving physical target masks across a successful epoch

The slots retain their marks while their labels move. In particular,
a replacement target cannot be queried in the same Step. The only
sources required to be live at the next epoch are surviving left
singletons and mates of unspent targets.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s u : c.At}
variable {x y x' y' : Labels E r} {p : Priority E r} {Δ : ℕ}
variable {z₀ : Layout (E ⊕ Fin r) F₀ K r} {z₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {t₀ : Table (Fin r) F₀ K} {t₁ : Table F₁ (Fin r) K}
variable {used₀ : F₀ → Bool} {used₁ : Fin r → Bool} {es : List Event}

def physical (p : Priority E r) (z₀ : Layout (E ⊕ Fin r) F₀ K r)
    (z₁ : Layout (E ⊕ Fin r) F₁ K r) (fs₀ : List F₀)
    (used₀ : F₀ → Bool) (used₁ : Fin r → Bool) (side : Bool) (g : ℕ) :=
  if side then ((lookupSlot (List.finRange r) (fun j => p.tag (z₁.basic j)) g).map used₁).getD false
  else ((lookupSlot fs₀ (fun j => p.tag (z₀.free j)) g).map used₀).getD false

omit [Field K] in
theorem physical₀ (p : Priority E r) {fs₀ : List F₀} (hc : ∀ j, j ∈ fs₀) (j : F₀) :
    p.physical z₀ z₁ fs₀ used₀ used₁ false (p.tag (z₀.free j)) = used₀ j := by
  simp [physical,lookupSlot_hit hc (free_inj p z₀)]

omit [Field K] in
theorem physical₁ (p : Priority E r) {fs₀ : List F₀} (j : Fin r) :
    p.physical z₀ z₁ fs₀ used₀ used₁ true (p.tag (z₁.basic j)) = used₁ j := by
  simp [physical,lookupSlot_hit (domain:=List.finRange r) (by simp) (basic_inj p z₁)]

namespace Sheet

variable [DecidableEq E] (q : Sheet p s x y Δ F₀ F₁)
variable (g : AtGrids u x' y' z₀ z₁ t₀ t₁) (h₀ : q.clock₀ es t₀ used₀ z₀)
    (h₁ : q.clock₁ es t₁ used₁ z₁)

include h₀ in
theorem carried_shadow (j : F₀) (k : Fin r) (hj : z₀.free j = .inr k) : used₀ j = true := by
  apply Tags.Clock.spent h₀
  change (∃ i, s.b₀ i = z₀.free j) ∨ q.blocked es false (z₀.free j)
  rw [hj]
  simp only [blocked,true_and]
  exact em _

include h₀ in
theorem carried_root (survive : ∀ i k, z₀.basic i = .inr k → q.v₀.basic i = .inr k)
    (i k : Fin r) (hi : z₀.basic i = .inr k) : (t₀.src i).edited = false := by
  apply Tags.Clock.active h₀ _ trivial
  change ¬q.blocked es false (z₀.basic i)
  rw [hi]
  have h : ∃ j, s.b₀ j = .inr k := ⟨i,by rw [←q.grid.left]; exact survive _ _ hi⟩
  simp [blocked,h]

include g h₀ h₁ in
theorem carried_left (i : Fin r) (e : E) (he : z₀.basic i = .inl e)
    (hf : p.physical z₀ z₁ q.fs₀ used₀ used₁ true (p.tag (.inl e)) = false) :
    (t₀.src i).edited = false := by
  have hm : matched u e := ⟨i,by rwa [←g.left]⟩
  obtain ⟨j,hj⟩ := (contains_equiv u.aligned e).mp hm
  rw [←g.right] at hj
  rw [←hj,physical₁] at hf
  apply Tags.Clock.active h₀ _ trivial
  change ¬q.blocked es false (z₀.basic i)
  rw [he]
  intro h
  have hit : q.blocked es true (z₁.basic j) := by rw [hj]; exact h
  have := Tags.Clock.spent h₁ j (.inr hit)
  simp [hf] at this

include g h₀ h₁ in
theorem carried_right (j : F₁) (e : E) (he : z₁.free j = .inl e)
    (hf : p.physical z₀ z₁ q.fs₀ used₀ used₁ false (p.tag (.inl e)) = false) :
    (t₁.src j).edited = false := by
  have hm := right_free g.right he
  obtain ⟨a,ha⟩ := z₀.labels.surjective (.inl e)
  cases a with
  | inl i => exact False.elim (hm ⟨i,by rw [←g.left]; exact ha⟩)
  | inr v =>
    change z₀.free v = .inl e at ha
    rw [←ha,physical₀ p q.hc₀] at hf
    apply Tags.Clock.active h₁ _ (.inr ⟨e,he⟩)
    change ¬q.blocked es true (z₁.free j)
    rw [he]
    intro h
    have hit : q.blocked es false (z₀.free v) := by rw [ha]; exact h
    have := Tags.Clock.spent h₀ v (.inr hit)
    simp [hf] at this

variable [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {cap : ℕ} {ps : List Stack.Exchange} {m : Frozen.Marks}
variable (hr : 0 < r) (run : q.phase cap es)
    (hit : ∃ e ∈ es, cost e = .win) (parsed : Stack.exchanges es = some ps)
    (play : q.graph.Plays [] ([],[]) es (Stack.back ps.reverse) m)
include hr run hit parsed play

theorem clock_left (done : (q.after₀ es).replay false (q.stream₀ ps) = some t₀) :
    q.clock₀ es t₀ (q.lane₀.marks m) (q.v₀.applyLeft (q.stream₀ ps)) := by
  have h := q.carried₀ hr run play
  have hf : (q.after₀ es).Front (q.stream₀ ps) (q.lane₀.marks m) :=
    (q.begin₀.run play (q.admissible₀ hr run)).epoch.1
  unfold clock₀ at h ⊢
  rw [←Layout.left_tags]
  refine h.replay hf ?_ (q.move_ok₀ hr run hit parsed) done
  intro w _
  exact ⟨w.g,by rw [←q.grid.left]; rfl⟩

theorem clock_right (done : (q.after₁ es).replay true (q.stream₁ ps) = some t₁) :
    q.clock₁ es t₁ (q.lane₁.marks m) (q.v₁.applyRight (q.stream₁ ps)) := by
  have h := q.carried₁ hr run play
  have hf : (q.after₁ es).Front (q.stream₁ ps) (q.lane₁.marks m) :=
    (q.begin₁.run play (q.admissible₁ hr run)).epoch.1
  unfold clock₁ at h ⊢
  rw [←Layout.right_tags]
  refine h.replay hf ?_ (q.move_ok₁ hr run hit parsed) done
  rintro w _ ⟨i,hi⟩
  rw [←q.grid.right] at hi
  exact q.v₁.disjoint _ _ hi

end Sheet
end WMI.GX.Net.Priority

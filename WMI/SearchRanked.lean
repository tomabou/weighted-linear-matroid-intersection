import WMI.SearchPriority

/-!
# Restoring priority validity from the two post-edit grids

The updated clock orders both ends of every ordinary pair. The exchange
inequalities use actual table validity, not an assumed stability of the
old exchange graph. Shadow labels in free slots need no historical key.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}

omit [Field K] in
structure Ranked (p : Priority E r) (v₀ : Layout (E ⊕ Fin r) F₀ K r)
    (v₁ : Layout (E ⊕ Fin r) F₁ K r)
    (d₀ : Table (Fin r) F₀ K) (d₁ : Table F₁ (Fin r) K) : Prop where
  key₀ : ∀ i, (d₀.src i).t = p.t false (p.tag (v₀.basic i))
  key₁ : ∀ i, (d₁.tgt i).t = p.t true (p.tag (v₁.basic i))
  free₀ : ∀ j e, v₀.free j = .inl e → (d₀.tgt j).t = p.t false (p.tag (.inl e))
  free₁ : ∀ j e, v₁.free j = .inl e → (d₁.src j).t = p.t true (p.tag (.inl e))

variable {v₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {d₀ : Table (Fin r) F₀ K} {d₁ : Table F₁ (Fin r) K}

theorem Ranked.valid (g : AtGrids s x y v₀ v₁ d₀ d₁)
    (hd₀ : d₀.Valid) (hd₁ : d₁.Valid) (ranked : Ranked p v₀ v₁ d₀ d₁)
    (paired : ∀ e, matched s e → p.t false (p.tag (.inl e)) < p.t true (p.tag (.inl e)))
    (free : ∀ e, ¬matched s e → p.t true (p.tag (.inl e)) < p.t false (p.tag (.inl e))) :
    p.Valid s x y := by
  refine ⟨?_,?_,paired,free⟩
  · intro i e hm hn he
    obtain ⟨j,hj⟩ := v₀.labels.surjective (.inl e)
    cases j with
    | inl j => exact False.elim (hm ⟨j,by rw [←g.left]; exact hj⟩)
    | inr j =>
      change v₀.free j = .inl e at hj
      have h : d₀.a i j ≠ 0 := by
        rw [g.slot₀]
        change v₀.A i (v₀.free j) ≠ 0
        rwa [g.mat₀,hj]
      have hp : (d₀.src i).p = (d₀.tgt j).p := by rw [g.key₀,g.left,g.free₀ j e hj,he]
      have ht := ((hd₀ _ _ h).2 hp).1
      rwa [ranked.key₀,g.left,ranked.free₀ j e hj] at ht
  · intro i e hm hn he
    obtain ⟨j,hj⟩ := v₁.labels.surjective (.inl e)
    cases j with
    | inl j => exact False.elim (hm (matched_right (i:=j) (by rw [←g.right]; exact hj)))
    | inr j =>
      change v₁.free j = .inl e at hj
      have h : d₁.a j i ≠ 0 := by
        rw [g.slot₁]
        change v₁.A i (v₁.free j) ≠ 0
        rwa [g.mat₁,hj]
      have hp : (d₁.src j).p = (d₁.tgt i).p := by rw [g.key₁,g.right,g.free₁ j e hj,he]
      have ht := ((hd₁ _ _ h).2 hp).1
      rwa [ranked.key₁,g.right,ranked.free₁ j e hj] at ht

variable [DecidableEq E] [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)
variable {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))
    (top : ℕ) (bound : ∀ i z, p.t i (p.tag z) ≤ top)

include hr result bound

theorem time_order (i : Bool) (e : E)
    (old : p.t (!i) (p.tag (.inl e)) < p.t i (p.tag (.inl e))) :
    let g := p.tag (.inl e)
    stamp top events (.source (!i) g) (p.t (!i) g) <
    stamp top events (.target i g) (p.t i g) := by
  intro g
  by_cases he : Event.ret (.source (!i) g) ∈ events
  · have hm : (freeze hp ht hl mask cut).mate i g = true := by
      rcases timed_source hp ht hl mask cut hr result he with ⟨_,_,j,_,hj⟩|⟨h,_⟩
      · cases p.inj hj
      · rwa [Bool.not_not] at h
    have htarg := (doubling_pop_iff hp ht hl mask cut hr result hm).mp he
    have t := return_times hp ht hl mask cut hr result hm he
    rw [stamp,stamp,ite_eq_left he,ite_eq_left htarg]
    omega
  · have hb : p.t (!i) g < p.t i g := old
    have hx : p.t i g ≤ top := bound _ _
    rw [stamp,stamp,ite_eq_right he]
    split <;> omega

theorem edited_pair_time (e : E) (hm : matched s e) :
    let p' := p.editedPriority top events
    p'.t false (p'.tag (.inl e)) < p'.t true (p'.tag (.inl e)) := by
  have hi := time_order hp ht hl mask cut hr result top bound true e (ht.paired e hm)
  have h₀ : Contains s.b₀ e := hm
  obtain ⟨i,hlft⟩ := hm
  obtain ⟨j,hrt⟩ := (contains_equiv s.aligned e).mp h₀
  have h₁ := stamp_left_basic hp ht hl mask cut hr result top i
  have h₂ := stamp_right_basic hp ht hl mask cut hr result top j
  simp only [hlft,hrt,Sum.isRight,Bool.false_eq_true,ite_false] at h₁ h₂
  change (p.editedPriority top events).t false (p.tag (.inl e)) <
    (p.editedPriority top events).t true (p.tag (.inl e))
  rw [h₁,h₂]
  exact hi

theorem edited_free_time (e : E) (hm : ¬matched s e) :
    let p' := p.editedPriority top events
    p'.t true (p'.tag (.inl e)) < p'.t false (p'.tag (.inl e)) := by
  have hi := time_order hp ht hl mask cut hr result top bound false e (ht.free e hm)
  have h₁ := stamp_right_free hp ht hl mask cut hr result top hm
  have h₂ := stamp_left_free hp ht hl mask cut hr result top hm
  dsimp only at h₁ h₂
  change (p.editedPriority top events).t true (p.tag (.inl e)) <
    (p.editedPriority top events).t false (p.tag (.inl e))
  rw [h₁,h₂]
  exact hi

theorem doubling_valid
    (g' : AtGrids s (editedLeft p s events x) (editedRight p s events y) v₀ v₁ d₀ d₁)
    (hd₀ : d₀.Valid) (hd₁ : d₁.Valid) (ranked : Ranked (p.editedPriority top events) v₀ v₁ d₀ d₁) :
    (p.editedPriority top events).Valid s (editedLeft p s events x) (editedRight p s events y) :=
  Ranked.valid g' hd₀ hd₁ ranked (edited_pair_time hp ht hl mask cut hr result top bound)
    (edited_free_time hp ht hl mask cut hr result top bound)

end WMI.GX.Net.Priority

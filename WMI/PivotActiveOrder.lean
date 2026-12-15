import WMI.SearchDebit

/-! # Frozen target order survives a real successful epoch

Order is required only on still-visible target slots.  The physical
dictionary itself is not sorted anew after a pivot.  This proof includes
right dummy endpoints and the return-time clock edits on failed paths. -/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {a b : Stage c F₀ F₁} {cap : ℕ} {es : List Event}


set_option maxHeartbeats 800000

def Earlier (p : Priority E r) (side : Bool) (x y : ℕ) :=
  p.t side y < p.t side x ∨ p.t side y = p.t side x ∧ x<y

structure ActiveOrder (a : Stage c F₀ F₁) (L : E → ℕ) (R : Fin r → ℕ) : Prop where
  left : ∀ {e f : E}, ¬matched a.state e → a.q.mask false (a.p.tag (.inl e))=false →
    ¬matched a.state f → a.q.mask false (a.p.tag (.inl f))=false →
    Earlier a.p false (a.p.tag (.inl e)) (a.p.tag (.inl f)) → L e<L f
  right : ∀ {i j : Fin r}, a.q.mask true (a.p.tag (a.state.b₁ i))=false →
    a.q.mask true (a.p.tag (a.state.b₁ j))=false →
    Earlier a.p true (a.p.tag (a.state.b₁ i)) (a.p.tag (a.state.b₁ j)) → R i<R j

private theorem preserve_left (h : a.Commit b cap es) (hr : 0 < r) {j : F₀} {e : E}
    (he : b.q.v₀.free j = .inl e) (free : b.q.mask false (b.p.tag (.inl e)) = false) :
    ¬matched a.state e ∧ a.q.mask false (a.p.tag (.inl e)) = false ∧
      b.p.t false (a.p.tag (.inl e)) = a.p.t false (a.p.tag (.inl e)) := by
  have changeP : b.p=a.q.updated es b.state := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := h
    exact hp
  rw [←he,h.same_tags] at free
  obtain ⟨full,_,ps,_,m,play,hz,_,_,_,_,_,_,_,_,hm,_⟩ := h
  have run := a.exact.mp full
  have front : (a.q.after₀ es).Front (a.q.stream₀ ps) (a.q.lane₀.marks m) :=
    (a.q.begin₀.run play (a.q.admissible₀ hr run)).epoch.1
  rw [hm,hz,physical₀ a.p a.q.hc₀] at free
  have keep : ∀ w ∈ a.q.stream₀ ps, j ≠ w.h := by
    rintro w hw rfl
    rw [front.marks w hw] at free
    contradiction
  rw [hz,Layout.stored_left _ _ _ keep] at he
  change (a.q.mask false (a.p.tag (a.q.v₀.free j)) ||
    decide (a.q.graph.Was m (.target false (a.p.tag (a.q.v₀.free j))))) = false at free
  rw [he,Bool.or_eq_false_iff,decide_eq_false_iff_not] at free
  have hm₀ := left_free a.q.grid.left he
  refine ⟨hm₀,free.1,?_⟩
  have no : Event.ret (.target false (a.p.tag (.inl e))) ∉ es :=
    fun hh => free.2 (Stair.nil.returned play hh)
  let p := a.p.editedPriority a.q.top es
  rw [changeP]
  change (p.completed a.q.labels a.state b.state).t false (p.tag (.inl e))=_
  rw [completed_left p a.q.hl,ite_eq_right (fun h => hm₀ h.1)]
  rw [show p.tag = a.p.tag from rfl]
  exact (stamp_left_free a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr run a.q.top hm₀).trans
    (by simp [stamp,no])

private theorem retain_left (h : a.Commit b cap es) (hr : 0<r) {e : E}
    (hm : ¬matched b.state e) (free : b.q.mask false (b.p.tag (.inl e))=false) :
    ¬matched a.state e ∧ a.q.mask false (a.p.tag (.inl e)) = false ∧
      b.p.t false (a.p.tag (.inl e)) = a.p.t false (a.p.tag (.inl e)) := by
  obtain ⟨x,hx⟩ := b.q.v₀.labels.surjective (.inl e)
  cases x with
  | inl j => exact False.elim (hm ⟨j,by rw [←b.q.grid.left]; exact hx⟩)
  | inr j => exact preserve_left h hr (j:=j) hx free

private theorem retain_right (h : a.Commit b cap es) (hr : 0 < r) {j : Fin r}
    (free : b.q.mask true (b.p.tag (b.state.b₁ j)) = false) :
    b.state.b₁ j = a.state.b₁ j ∧ a.q.mask true (a.p.tag (a.state.b₁ j)) = false ∧
      b.p.t true (a.p.tag (a.state.b₁ j)) = a.p.t true (a.p.tag (a.state.b₁ j)) := by
  have changeP : b.p=a.q.updated es b.state := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := h
    exact hp
  rw [←b.q.grid.right,h.same_tags] at free
  obtain ⟨full,_,ps,_,m,play,_,hz,_,_,_,_,_,_,_,hm,_⟩ := h
  have run := a.exact.mp full
  have front : (a.q.after₁ es).Front (a.q.stream₁ ps) (a.q.lane₁.marks m) :=
    (a.q.begin₁.run play (a.q.admissible₁ hr run)).epoch.1
  rw [hm,hz,physical₁] at free
  have keep : ∀ w ∈ a.q.stream₁ ps, j ≠ w.h := by
    rintro w hw rfl
    rw [front.marks w hw] at free
    contradiction
  have he : b.state.b₁ j = a.state.b₁ j := by
    rw [←b.q.grid.right,←a.q.grid.right,hz,Layout.stored_right _ _ _ keep]
  change (a.q.mask true (a.p.tag (a.q.v₁.basic j)) ||
    decide (a.q.graph.Was m (.target true (a.p.tag (a.q.v₁.basic j))))) = false at free
  rw [a.q.grid.right,Bool.or_eq_false_iff,decide_eq_false_iff_not] at free
  refine ⟨he,free.1,?_⟩
  have no : Event.ret (.target true (a.p.tag (a.state.b₁ j))) ∉ es :=
    fun hh => free.2 (Stair.nil.returned play hh)
  let p := a.p.editedPriority a.q.top es
  rw [changeP]
  have init : (p.completed a.q.labels a.state b.state).t true (p.tag (a.state.b₁ j))=
      p.t true (a.p.tag (a.state.b₁ j)) := by
    cases w : a.state.b₁ j with
    | inl e =>
      rw [completed_right p a.q.hl,ite_eq_right (fun h => h.1 (matched_right w))]
      rfl
    | inr k => exact completed_single p a.q.hl _ _ _
  exact init.trans ((stamp_right_basic a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr run a.q.top j).trans
    (by simp [stamp,no]))

theorem ActiveOrder.commit {L : E → ℕ} {R : Fin r → ℕ} (O : a.ActiveOrder L R)
    (h : a.Commit b cap es) (hr : 0<r) : b.ActiveOrder L R := by
  constructor
  · intro e f em eh fm fh he
    obtain ⟨x,y,z⟩ := retain_left h hr em eh
    obtain ⟨i,j,k⟩ := retain_left h hr fm fh
    unfold Earlier at he
    rw [h.same_tags,z,k] at he
    exact O.left x y i j he
  · intro s t hs ht he
    obtain ⟨x,y,z⟩ := retain_right h hr hs
    obtain ⟨i,j,k⟩ := retain_right h hr ht
    unfold Earlier at he
    rw [h.same_tags,x,i,z,k] at he
    exact O.right y j he

end WMI.GX.Net.Priority.Stage

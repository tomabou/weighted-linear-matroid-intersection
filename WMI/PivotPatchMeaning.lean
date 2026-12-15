import WMI.PivotPatchLoop

/-! # Representation of both promoted endpoints on the very same key tape -/
namespace WMI.PivotCache.Promote
open WMI.RAM WMI.Packed.Walk WMI.Search WMI.GX WMI.GX.Augment
open WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link

variable {E K F₀ F₁ : Type} [Field K] {b a r cap M : ℕ} {s t : State b}
  {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {u z : Stage c F₀ F₁}
  {ds : List (V E r)} {es : List Event} {f : V E r → Bool}
  [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]

theorem result (h : u.Commit z cap es) :
    z.q.labels=u.q.labels ∧ z.q.top=u.q.top+es.length+1 ∧ z.p=u.q.updated es z.state ∧
    z.x=afterLeft u.state.b₀ z.state.b₀ (u.p.editedLeft u.state es u.x) ∧
    z.y=afterRight u.state.b₀ z.state.b₀ (u.p.editedRight u.state es u.y) ∧
    ∀ j, (∃ i, z.state.b₀ i=.inr j) → ∃ i, u.state.b₀ i=.inr j := by
  obtain ⟨_,_,_,_,_,_,hz,_,_,_,labels,_,_,_,top,_,hx,hy,priority,_,_,
    _,_,_,_,_,_,_,chain,_⟩ := h
  rw [←z.q.grid.left,hz]
  exact ⟨labels,top,priority,hx,hy,fun j ⟨i,hi⟩ => ⟨i,chain.left_single hi⟩⟩

omit [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] in
theorem tagBound (align : Edit.Aligned u.p u.q.labels) (x : E ⊕ Fin r) :
    u.p.tag x < u.q.labels.length+r := by
  cases x with
  | inl y => exact (align.normal.1 y).trans_le (Nat.le_add_right _ _)
  | inr i => rw [align.normal.2];omega

omit [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] in
theorem before (align : Edit.Aligned u.p u.q.labels) (data : Edit.After u s a es f)
    (d : Bool) (x : E ⊕ Fin r) :
    atKey s a (u.p.tag x) d = Edit.encoded b
      (record (u.p.editedPriority u.q.top es)
        (u.p.editedLeft u.state es u.x) (u.p.editedRight u.state es u.y) f
          (fun _ => 0) (d,x)).key := by
  apply Edit.encode_slot
  apply data
  rw [List.getElem?_map]
  have h := align.exists_at u.q.hl (d,x)
  rw [show (ordered u.p u.q.labels)[ix (u.p.tag x) d]? = some (d,x) from h]
  rfl

private theorem lowered (b : ℕ) (a : ℤ) :
    Bin.eval .sub (Signed.enc b a) (word b 1) = Signed.enc b (a-1) := by
  rw [←Signed.enc_one,Signed.sub]

private theorem not_lowered (b : ℕ) (a : ℤ) :
    Bin.eval .sub (Signed.enc b a) (word b 0) = Signed.enc b a := by
  rw [←Signed.enc_zero,Signed.sub,sub_zero]

set_option maxHeartbeats 900000 in
theorem after (h : u.Commit z cap es) (align : Edit.Aligned u.p u.q.labels)
    (data : Edit.After u s a es f) (upd : Change s t a u.q.labels.length u.p ds)
    (act : ∀ d x, (d,x) ∈ ds ↔ Patch.changes u.state.b₀ z.state.b₀ d x)
    (d : Bool) (x : E ⊕ Fin r) :
    atKey t a (u.p.tag x) d = Edit.encoded b (Edit.old z f (d,x)).key := by
  obtain ⟨_,_,hp,hx,hy,surv⟩ := result h
  have hgTag : (u.q.updated es z.state).tag = (u.p.editedPriority u.q.top es).tag := rfl
  rw [Sheet.updated] at hgTag
  have old := before align data
  have move := upd d x
  unfold Edit.old
  rw [hp,hx,hy,Sheet.updated]
  cases d
  case false =>
    cases x with
    | inl y =>
      by_cases gone : matched u.state y ∧ ¬matched z.state y
      · have hit : (false,.inl y) ∈ ds := (act _ _).2 gone
        have hg : Contains u.state.b₀ y ∧ ¬Contains z.state.b₀ y := gone
        rw [move.1 hit,turn,old,old]
        simp only [record,Edit.encoded,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,
          afterLeft,ite_eq_left hg,ite_eq_left (align.normal.1 y),lowered,wAdd]
        rw [hgTag,completed_ordinary _ u.q.hl,ite_eq_left gone]
      · have hit : (false,.inl y) ∉ ds := fun he => gone ((act _ _).mp he)
        have hg : ¬(Contains u.state.b₀ y ∧ ¬Contains z.state.b₀ y) := gone
        rw [move.2 hit,old]
        simp only [record,Edit.encoded,Bool.false_eq_true,ite_false,afterLeft,ite_eq_right hg]
        rw [hgTag,completed_ordinary _ u.q.hl,ite_eq_right gone]
    | inr j =>
      by_cases gone : (∃ i, u.state.b₀ i=.inr j) ∧ ¬∃ i, z.state.b₀ i=.inr j
      · have hit : (false,.inr j) ∈ ds := (act _ _).2 gone
        have shadow : ¬(u.p.tag (.inr j)<u.q.labels.length) := by rw [align.normal.2];omega
        rw [move.1 hit,turn,old,old]
        simp only [record,Edit.encoded,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,
          afterLeft,ite_eq_right shadow,not_lowered,wAdd]
        rw [hgTag,completed_left _ u.q.hl,ite_eq_left gone]
      · have hit : (false,.inr j) ∉ ds := fun he => gone ((act _ _).mp he)
        rw [move.2 hit,old]
        simp only [record,Edit.encoded,Bool.false_eq_true,ite_false,afterLeft]
        rw [hgTag,completed_left _ u.q.hl,ite_eq_right gone]
  case true =>
    cases x with
    | inl y =>
      by_cases ins : ¬matched u.state y ∧ matched z.state y
      · have hit : (true,.inl y) ∈ ds := (act _ _).2 ins
        have hg : ¬Contains u.state.b₀ y ∧ Contains z.state.b₀ y := ins
        rw [move.1 hit,turn,old,old]
        simp only [record,Edit.encoded,Bool.false_eq_true,ite_false,Bool.not_true,ite_true,
          afterRight,ite_eq_left hg,ite_eq_left (align.normal.1 y),lowered,wAdd]
        rw [hgTag,completed_right _ u.q.hl,ite_eq_left ins]
        congr 2
        omega
      · have hit : (true,.inl y) ∉ ds := fun he => ins ((act _ _).mp he)
        have hg : ¬(¬Contains u.state.b₀ y ∧ Contains z.state.b₀ y) := ins
        rw [move.2 hit,old]
        simp only [record,Edit.encoded,ite_true,afterRight,ite_eq_right hg]
        rw [hgTag,completed_right _ u.q.hl,ite_eq_right ins]
    | inr j =>
      have hit : (true,.inr j) ∉ ds := by
        intro hh
        have h : (¬∃ i, u.state.b₀ i=.inr j) ∧ ∃ i, z.state.b₀ i=.inr j := (act _ _).mp hh
        exact h.1 (surv j h.2)
      rw [move.2 hit,old]
      simp only [record,Edit.encoded,ite_true,afterRight]
      rw [hgTag,completed_single _ u.q.hl]
  

theorem new_keys (h : u.Commit z cap es) (align : Edit.Aligned u.p u.q.labels)
    (data : Edit.After u s a es f) (upd : Change s t a u.q.labels.length u.p ds)
    (act : ∀ d x, (d,x) ∈ ds ↔ Patch.changes u.state.b₀ z.state.b₀ d x)
    (small : z.Small M) (fit : 2*(M+1)<2^b) (endAt : u.q.top+es.length+1<2^b) :
    Edit.Initial z t a f := by
  intro j e he
  rw [List.getElem?_map] at he
  cases hx : (ordered z.p z.q.labels)[j]? with
  | none => rw [hx] at he; contradiction
  | some v =>
    rw [hx,Option.map_some,Option.some.injEq] at he
    subst e
    have addr := (align.commit h).loc hx
    rw [h.same_tags] at addr
    rw [←addr]
    apply Edit.decode_slot
    · exact after h align data upd act v.1 v.2
    · have := small v.2
      simp only [Signed.Fits,Edit.old,record]
      split <;> omega
    · have top := (result h).2.1
      exact (z.bound v.1 v.2).trans_lt (top.symm ▸ endAt)
    · omega

end WMI.PivotCache.Promote

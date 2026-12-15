import WMI.SearchBandWindow

/-!
# Active physical axes from the current slot bijections
-/
namespace WMI.Search.Build.Band
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {w : ℕ} {v₀ v₁ : Node}

structure Axis (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ) where
  label : Fin w → (E ⊕ Fin r)
  live : Fin w → Bool
  inj : Function.Injective label
  hits : ∀ i, live i=true → Stripe.Eligible A side (.target side (A.p.tag (label i)))
  covers : ∀ x, Stripe.Eligible A side x →
    ∃ i, live i=true ∧ x=.target side (A.p.tag (label i))

noncomputable def Axis.pos (X : Axis A side w) (x : Node) : ℕ := by
  classical
  exact if h : ∃ i, A.p.tag (X.label i)=Parser.label x then h.choose.val else 0

noncomputable def Axis.items (X : Axis A side w) (j : ℕ) : Stripe.Item :=
  if h : j<w then
    ⟨A.p.tag (X.label ⟨j,h⟩),X.live ⟨j,h⟩,Stripe.token A side (X.label ⟨j,h⟩)⟩
  else ⟨0,false,0⟩

omit [DecidableEq E] [DecidableEq K] in
theorem Axis.index (X : Axis A side w) (i : Fin w) :
    X.pos (.target side (A.p.tag (X.label i)))=i.val := by
  classical
  have h : ∃ j, A.p.tag (X.label j)=Parser.label (.target side (A.p.tag (X.label i))) :=
    ⟨i,rfl⟩
  rw [Axis.pos,dite_eq_left h]
  exact congrArg Fin.val (X.inj (A.p.inj h.choose_spec))

omit [DecidableEq E] [DecidableEq K] in
theorem Axis.labels (X : Axis A side w) : Labels A side w X.pos X.items := by
  constructor
  · intro _ hv
    obtain ⟨i,_,rfl⟩ := X.covers _ hv
    rw [X.index,items,dite_eq_left i.isLt]
  · intro _ hv
    obtain ⟨i,h,rfl⟩ := X.covers _ hv
    rw [X.index,items,dite_eq_left i.isLt]
    exact h
  · intro j hj onSlot
    rw [items,dite_eq_left hj] at onSlot
    exact ⟨_,X.hits ⟨j,hj⟩ onSlot,X.index _⟩
  · intro _ hv z hz
    obtain ⟨i,_,rfl⟩ := X.covers _ hv
    have := A.p.inj (Node.target.inj hz).2
    rw [X.index,items,dite_eq_left i.isLt,←this]

noncomputable def right (A : Priority.Stage c F₀ F₁) (ρ : Equiv.Perm (Fin r)) :
    Axis A true r where
  label i := A.state.b₁ (ρ i)
  live i := !(A.q.mask true (A.p.tag (A.state.b₁ (ρ i))))
  inj := by
    rw [←A.q.grid.right]
    exact fun _ _ h => ρ.injective (Sum.inl.inj (A.q.v₁.labels.injective h))
  hits i active := ⟨ρ i,rfl,by simpa using active⟩
  covers := by
    intro _ hx
    obtain ⟨j,rfl,h⟩ := hx
    refine ⟨ρ.symm j,?_,?_⟩ <;> simp [h]

omit [DecidableEq E] [DecidableEq K] in
theorem right_index (A : Priority.Stage c F₀ F₁) (ρ : Equiv.Perm (Fin r)) (j : Fin r) :
    (right A ρ).pos (.target true (A.p.tag (A.state.b₁ j)))=(ρ.symm j).val := by
  have h := (right A ρ).index (ρ.symm j)
  simpa only [show (right A ρ).label (ρ.symm j)=A.state.b₁ j by
    change A.state.b₁ (ρ (ρ.symm j))=_;rw [Equiv.apply_symm_apply]] using h

noncomputable def leftTag (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (Z : TwinDual.Layout r n) :=
  (Z.data false).perm.trans π.symm

noncomputable def leftFlag (A : Priority.Stage c F₀ F₁) (i : E ⊕ Fin r) :=
  match A.q.v₀.labels.symm i with
  | .inl _ => false
  | .inr _ => !(A.q.mask false (A.p.tag i))

omit [DecidableEq E] [DecidableEq K] in
theorem left_live (A : Priority.Stage c F₀ F₁) (j : F₀) :
    leftFlag A (A.q.v₀.free j) = !(A.q.mask false (A.p.tag (A.q.v₀.free j))) := by
  rw [leftFlag,show A.q.v₀.labels.symm (A.q.v₀.free j)=.inr j from
    A.q.v₀.labels.symm_apply_apply _]

noncomputable def left (A : Priority.Stage c F₀ F₁) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (Z : TwinDual.Layout r n) : Axis A false (cols r n) where
  label := leftTag π Z
  live i := leftFlag A (leftTag π Z i)
  inj := (leftTag π Z).injective
  hits := by
    intro i active
    obtain ⟨j,hj⟩ := A.q.v₀.labels.surjective (leftTag π Z i)
    rw [←hj] at active ⊢
    cases j with
    | inl j => simp [leftFlag] at active
    | inr j =>
      change leftFlag A (A.q.v₀.free j)=true at active
      rw [left_live] at active
      have hm : A.q.mask false (A.p.tag (A.q.v₀.free j))=false := by simpa using active
      change Stripe.Eligible A false (.target false (A.p.tag (A.q.v₀.free j)))
      cases eq : A.q.v₀.free j with
      | inl e => exact ⟨e,rfl,Priority.left_free A.q.grid.left eq,by rw [←eq];exact hm⟩
      | inr k => rw [A.q.shadow _ _ eq] at hm;contradiction
  covers := by
    intro _ hx
    obtain ⟨e,rfl,free,live⟩ := hx
    obtain ⟨j,hj⟩ := A.q.v₀.labels.surjective (.inl e)
    refine ⟨(leftTag π Z).symm (.inl e),?_⟩
    rw [Equiv.apply_symm_apply]
    cases j with
    | inl j => exact False.elim (free ⟨j,by rw [←A.q.grid.left];exact hj⟩)
    | inr j =>
      have eq : A.q.v₀.free j=.inl e := hj
      rw [←eq,left_live,eq,live];exact ⟨rfl,rfl⟩

omit [DecidableEq E] [DecidableEq K] in
theorem left_index (A : Priority.Stage c F₀ F₁) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (Z : TwinDual.Layout r n) (e : E) :
    (left A π Z).pos (.target false (A.p.tag (.inl e)))=
      ((Z.data false).perm.symm (π (.inl e))).val := by
  have h := (left A π Z).index ((leftTag π Z).symm (.inl e))
  rw [show (left A π Z).label ((leftTag π Z).symm (.inl e))=.inl e from
    (leftTag π Z).apply_symm_apply _] at h
  exact h

end WMI.Search.Build.Band

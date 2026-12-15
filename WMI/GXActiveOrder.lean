import WMI.PivotActiveOrder
import WMI.PivotResidentRank

/-! The two independent RAM sorts use different physical index sets.
Convert both orientations from physical-to-logical sorted output to
the active inverse order, with the permanent tag as tie-break. -/
namespace WMI.GX.Net.Priority.Stage
open WMI.PivotCache.Rebase.Register
variable {E K L R : Type} [Field K] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {z : Stage c L R} {ord : Equiv.Perm (Fin n)} {ρ : Equiv.Perm (Fin r)}
  {π : (E ⊕ Fin r) ≃ Fin n}

private theorem inverse_lt {p : Priority E r} {x : Bool}
    (idx : Equiv.Perm (Fin n)) (tag : Fin n → ℕ)
    (sort : ∀ i j : Fin n, i<j → Earlier p x (tag (idx i)) (tag (idx j)))
    {i j : Fin n} (h : Earlier p x (tag i) (tag j)) :
    (idx.symm i).val < (idx.symm j).val := by
  rcases lt_trichotomy (idx.symm i) (idx.symm j) with lt|eq|gt
  · exact lt
  · have same := idx.symm.injective eq
    subst j
    unfold Earlier at h
    omega
  · have anti := sort _ _ gt
    rw [idx.apply_symm_apply,idx.apply_symm_apply] at anti
    unfold Earlier at *
    omega

theorem ActiveOrder.fromSorted
    (tags : ∀ i, z.p.tag i=(π i).val)
    (left : SortedStep.order z.p false ord)
    (right : ∀ i j : Fin r, i<j →
      z.p.t true (z.p.tag (z.state.b₁ (ρ j)))<z.p.t true (z.p.tag (z.state.b₁ (ρ i))) ∨
      z.p.t true (z.p.tag (z.state.b₁ (ρ i)))=z.p.t true (z.p.tag (z.state.b₁ (ρ j))) ∧
      z.p.tag (z.state.b₁ (ρ i))<z.p.tag (z.state.b₁ (ρ j))) :
    z.ActiveOrder (fun e => (ord.symm (π (.inl e))).val) (fun j => (ρ.symm j).val) := by
  constructor
  · intro e f _ _ _ _ H
    rw [tags,tags] at H
    exact inverse_lt (x:=false) (p:=z.p) ord Fin.val left H
  · intro i j _ _ H
    apply inverse_lt (x:=true) (p:=z.p) ρ (fun t => z.p.tag (z.state.b₁ t)) _ H
    intro k l lt
    have h := right k l lt
    exact h.imp_right (fun ⟨e,h⟩ => ⟨e.symm,h⟩)

end WMI.GX.Net.Priority.Stage

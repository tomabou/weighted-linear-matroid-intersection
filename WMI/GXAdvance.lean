import WMI.GXMatching
import WMI.CostTrace

/-!
# Repricing a paired augmentation

The path enters precisely one more label than it removes. At its end, a
newly matched label gains one on the right; a newly free label loses one
on the left. This module derives the resulting pair/price conditions and
aligns the two concrete ordered bases. The directional dictionary and
price-view obligations are explicit.
-/
namespace WMI.GX.Augment

variable {E K : Type} [Field K] {r : ℕ}
variable {L R L' R' : Slots E r} {i z : Fin r} {ins outs : List E}

def Contains (L : Slots E r) (a : E) : Prop := ∃ t, L t = .inl a

instance [DecidableEq E] (L : Slots E r) (a : E) : Decidable (Contains L a) := by
  unfold Contains
  infer_instance

theorem Contains.update {a e : E} (he : Contains (Function.update L i (.inl a)) e) :
    Contains L e ∨ e = a := by
  obtain ⟨k,hk⟩ := he
  by_cases h : k = i
  · subst k; rw [Function.update_self] at hk; exact .inr (Sum.inl.inj hk).symm
  · rw [Function.update_of_ne h] at hk
    exact .inl ⟨k,hk⟩

theorem Chain.enters (p : Chain L R i L' R' ins outs) {e : E} (he : Contains L' e) :
    Contains L e ∨ e ∈ ins := by
  induction p with
  | close =>
    rcases he.update with h|h
    · exact .inl h
    · exact .inr (by simp [h])
  | more _ _ _ _ _ ih =>
    rcases ih he with h|h
    · rcases h.update with h|h
      · exact .inl h
      · exact .inr (by simp [h])
    · exact .inr (List.mem_cons_of_mem _ h)

theorem singleton_before {e : E} {j : Fin r}
    (h : Function.update L i (.inl e) j = .inr z) : L j = .inr z := by
  by_cases hji : j = i
  · subst j; simp at h
  · rwa [Function.update_of_ne hji] at h

theorem Chain.left_single (p : Chain L R i L' R' ins outs) {j : Fin r} (h : L' j = .inr z) :
    L j = .inr z := by
  induction p with
  | close => exact singleton_before h
  | more _ _ _ _ _ ih => exact singleton_before (ih h)

theorem Chain.right_single (p : Chain L R i L' R' ins outs) {j : Fin r} (h : R' j = .inr z) :
    R j = .inr z := by
  induction p with
  | close => exact singleton_before h
  | more _ _ _ _ _ ih => exact singleton_before (ih h)

theorem enters_tight {w : E → ℤ} {x y : E ⊕ Fin r → ℤ} {a b : E ⊕ Fin r}
    (h : Cost.Trace.Tight w x y a b ins outs) {e : E} (he : e ∈ ins) :
    x (.inl e) + y (.inl e) = w e - 1 := by
  induction h with
  | terminal _ _ hp => rw [List.mem_singleton.mp he]; exact hp
  | through _ _ hp _ _ ih =>
    rcases List.mem_cons.mp he with h|h
    · rw [h]; exact hp
    · exact ih h

variable [DecidableEq E]

def afterLeft (L L' : Slots E r) (x : E ⊕ Fin r → ℤ) : E ⊕ Fin r → ℤ
  | .inl e => if Contains L e ∧ ¬ Contains L' e then x (.inl e) - 1 else x (.inl e)
  | .inr k => x (.inr k)

def afterRight (L L' : Slots E r) (y : E ⊕ Fin r → ℤ) : E ⊕ Fin r → ℤ
  | .inl e => if ¬ Contains L e ∧ Contains L' e then y (.inl e) + 1 else y (.inl e)
  | .inr k => y (.inr k)

variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : E ⊕ Fin r → ℤ} {Δ : ℕ} {a b : E ⊕ Fin r}

theorem Chain.pairs (q : Chain s.b₀ s.b₁ i L' R' ins outs)
    (h : Prices c s x y Δ) (hw : Cost.Trace.Tight c.w x y a b ins outs) (e : E) :
    let sum := afterLeft s.b₀ L' x (.inl e) + afterRight s.b₀ L' y (.inl e)
    c.w e - 1 ≤ sum ∧ (Contains L' e → sum = c.w e) := by
  by_cases ho : Contains s.b₀ e
  · obtain ⟨j,hj⟩ := ho
    have he := h.matched j e hj
    have old : Contains s.b₀ e := ⟨j,hj⟩
    by_cases hn : Contains L' e <;> simp [afterLeft,afterRight,old,hn] <;> omega
  · by_cases hn : Contains L' e
    · have he := enters_tight hw ((q.enters hn).resolve_left ho)
      simp [afterLeft,afterRight,ho,hn]
      omega
    · simpa [afterLeft,afterRight,ho,hn] using h.lower e

/-- Given the actual two replayed grids and the post-replay signed price
view, this restores all matching-boundary hypotheses. No new total weight,
post-optimality, price lower bound or deficit drop is assumed. -/
theorem Chain.restore {F₀ F₁ : Type} {a₀ : Layout (E ⊕ Fin r) F₀ K r}
    {a₁ : Layout (E ⊕ Fin r) F₁ K r}
    {t₀ : Table (Fin r) F₀ K} {t₁ : Table F₁ (Fin r) K}
    (q : Chain s.b₀ s.b₁ i a₀.basic a₁.basic ins outs)
    (h : Prices c s x y Δ) (hw : Cost.Trace.Tight c.w x y a b ins outs)
    (hs : s.b₀ i = .inr z)
    (h₀ : a₀.Represents (copyCols D₀ c.q)) (h₁ : a₁.Represents (copyCols D₁ (c.q ∘ c.π)))
    (e₀ : t₀.a = a₀.grid) (e₁ : t₁.a = a₁.grid.transpose)
    (v₀ : t₀.Valid) (v₁ : t₁.Valid)
    (k₀ : ∀ j, (t₀.src j).p = afterLeft s.b₀ a₀.basic x (a₀.basic j))
    (k₁ : ∀ j, (t₁.tgt j).p = -afterRight s.b₀ a₀.basic y (a₁.basic j))
    (f₀ : ∀ j e, a₀.free j = .inl e → (t₀.tgt j).p = afterLeft s.b₀ a₀.basic x (.inl e))
    (f₁ : ∀ j e, a₁.free j = .inl e → (t₁.src j).p = -afterRight s.b₀ a₀.basic y (.inl e)) :
    ∃ u : c.At, u.b₀ = a₀.basic ∧ u.b₁ = a₁.basic ∧
      u.A₀ = a₀.A ∧ u.A₁ = a₁.A ∧ u.deficit + 1 = s.deficit ∧
      Prices c u (afterLeft s.b₀ a₀.basic x) (afterRight s.b₀ a₀.basic y) Δ ∧
      total (Sum.elim c.w (fun _ => 0)) u.b₀ - total (Sum.elim c.w (fun _ => 0)) s.b₀ =
        (ins.map c.w).sum - (outs.map c.w).sum := by
  have hi : Function.Injective s.b₀ :=
    (show CommonBasis (copyCols D₀ c.q) (copyCols D₀ c.q) s.b₀ from
      ⟨s.left.basis,s.left.basis⟩).injective
  obtain ⟨σ,hσ⟩ := q.align hi (start s.aligned hs)
  let u : c.At := ⟨a₀.basic,a₁.basic,a₀.A,a₁.A,h₀,h₁,σ,hσ⟩
  refine ⟨u,rfl,rfl,rfl,rfl,q.deficit hs,?_,q.weight hs c.w⟩
  exact ⟨Layout.left_live h₀ e₀ v₀ k₀ f₀,Layout.right_live h₁ e₁ v₁ k₁ f₁,
    fun e => (q.pairs h hw e).1, fun j e hj => (q.pairs h hw e).2 ⟨j,hj⟩,
    fun j k hj => h.roots j k (q.left_single hj),
    fun j k hj => h.terminals j k (q.right_single hj)⟩

end WMI.GX.Augment


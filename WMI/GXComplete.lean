import WMI.GXTags
import WMI.GXEpoch

/-!
# Successful GX boundary update by two executable pivot replays

Given two live stack projections, their label pairing and a tight walk,
both guarded replays succeed. Every new basic and permanent free key is
derived from the old price view; the resulting dictionaries satisfy the
matching, optimality and potential invariants. Spent marks and darkness
of previously exhausted roots survive the update.
-/

namespace WMI.GX.Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {L R L' R' : Slots E r} {ρ σ : Equiv.Perm (Fin r)}

theorem contains_equiv (h : ∀ t, Aligned (L t) (R (ρ t))) (e : E) :
    Contains L e ↔ Contains R e := by
  constructor
  · rintro ⟨i,hi⟩
    have ha := h i
    rw [hi] at ha
    refine ⟨ρ i,?_⟩
    generalize R (ρ i) = a at ha ⊢
    cases ha
    rfl
  · rintro ⟨j,hj⟩
    have ha := h (ρ.symm j)
    rw [Equiv.apply_symm_apply,hj] at ha
    refine ⟨ρ.symm j,?_⟩
    generalize L (ρ.symm j) = a at ha ⊢
    cases ha
    rfl

variable [DecidableEq E]

theorem afterRight_equiv (h : ∀ t, Aligned (L t) (R (ρ t)))
    (h' : ∀ t, Aligned (L' t) (R' (σ t))) (y : E ⊕ Fin r → ℤ) :
    afterRight R R' y = afterRight L L' y := by
  funext e
  cases e with
  | inr => rfl
  | inl a => simp only [afterRight, ← contains_equiv h, ← contains_equiv h']

variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : E ⊕ Fin r → ℤ} {Δ : ℕ} {a b : E ⊕ Fin r}
variable {i z : Fin r} {ins outs : List E}
variable {v₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {d₀ : Table (Fin r) F₀ K} {d₁ : Table F₁ (Fin r) K}
variable {used₀ : F₀ → Bool} {used₁ : Fin r → Bool}
variable {ms₀ : List (Table.Move (Fin r) F₀)} {ms₁ : List (Table.Move F₁ (Fin r))}

structure AtGrids (s : c.At) (x y : E ⊕ Fin r → ℤ)
    (v₀ : Layout (E ⊕ Fin r) F₀ K r) (v₁ : Layout (E ⊕ Fin r) F₁ K r)
    (d₀ : Table (Fin r) F₀ K) (d₁ : Table F₁ (Fin r) K) : Prop where
  left : v₀.basic = s.b₀
  right : v₁.basic = s.b₁
  mat₀ : v₀.A = s.A₀
  mat₁ : v₁.A = s.A₁
  slot₀ : d₀.a = v₀.grid
  slot₁ : d₁.a = v₁.grid.transpose
  key₀ : ∀ j, (d₀.src j).p = x (v₀.basic j)
  key₁ : ∀ j, (d₁.tgt j).p = -y (v₁.basic j)
  free₀ : ∀ j e, v₀.free j = .inl e → (d₀.tgt j).p = x (.inl e)
  free₁ : ∀ j e, v₁.free j = .inl e → (d₁.src j).p = -y (.inl e)

variable [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]

theorem AtGrids.complete (g : AtGrids s x y v₀ v₁ d₀ d₁)
    (h : Prices c s x y Δ) (hs : s.b₀ i = .inr z)
    (hf₀ : d₀.Front ms₀ used₀) (hf₁ : d₁.Front ms₁ used₁)
    (q : Chain s.b₀ s.b₁ i (v₀.applyLeft ms₀).basic (v₁.applyRight ms₁).basic ins outs)
    (hw : Cost.Trace.Tight c.w x y a b ins outs) :
    let z₀ := v₀.applyLeft ms₀
    let z₁ := v₁.applyRight ms₁
    let x' := afterLeft s.b₀ z₀.basic x
    let y' := afterRight s.b₀ z₀.basic y
    ∃ u : c.At, ∃ t₀ t₁, d₀.replay false ms₀ = some t₀ ∧ d₁.replay true ms₁ = some t₁ ∧
      AtGrids u x' y' z₀ z₁ t₀ t₁ ∧ t₀.Front [] used₀ ∧ t₁.Front [] used₁ ∧
      (∀ j, d₀.Dark j → t₀.Dark j) ∧ (∀ j, d₁.Dark j → t₁.Dark j) ∧
      u.deficit + 1 = s.deficit ∧ Prices c u x' y' Δ ∧
      total (Sum.elim c.w (fun _ => 0)) u.b₀ - total (Sum.elim c.w (fun _ => 0)) s.b₀ =
        (ins.map c.w).sum - (outs.map c.w).sum := by
  have h₀ : v₀.Represents (copyCols D₀ c.q) := by
    rw [Layout.Represents,g.left,g.mat₀]
    exact s.left
  have h₁ : v₁.Represents (copyCols D₁ (c.q ∘ c.π)) := by
    rw [Layout.Represents,g.right,g.mat₁]
    exact s.right
  obtain ⟨h₀',t₀,hr₀,ha₀,ht₀,hd₀⟩ := Layout.replay_left h₀ g.slot₀ hf₀
  obtain ⟨h₁',t₁,hr₁,ha₁,ht₁,hd₁⟩ := Layout.replay_right h₁ g.slot₁ hf₁
  have k₀ := Layout.left_transport g.key₀ g.free₀ hf₀.valid hf₀.plan hr₀
    (fun j k hj => by rw [g.left]; exact q.left_single hj)
  have k₁ := Layout.right_transport g.key₁ g.free₁ hf₁.valid hf₁.plan hr₁
    (fun j k hj => by rw [g.right]; exact q.right_single hj)
  have hi : Function.Injective s.b₀ :=
    (show CommonBasis (copyCols D₀ c.q) (copyCols D₀ c.q) s.b₀ from
      ⟨s.left.basis,s.left.basis⟩).injective
  obtain ⟨σ,hσ⟩ := q.align hi (start s.aligned hs)
  dsimp only at k₀ k₁
  rw [g.left] at k₀
  rw [g.right,afterRight_equiv s.aligned hσ] at k₁
  obtain ⟨u,hu₀,hu₁,hm₀,hm₁,deficit,hp,gain⟩ :=
    q.restore h hw hs h₀' h₁' ha₀ ha₁ ht₀.valid ht₁.valid k₀.1 k₁.1 k₀.2 k₁.2
  exact ⟨u,t₀,t₁,hr₀,hr₁,⟨hu₀.symm,hu₁.symm,hm₀.symm,hm₁.symm,
    ha₀,ha₁,k₀.1,k₁.1,k₀.2,k₁.2⟩,ht₀,ht₁,hd₀,hd₁,deficit,hp,gain⟩

end WMI.GX.Augment

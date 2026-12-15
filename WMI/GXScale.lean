import WMI.GXHungarian

/-!
# Closing a scale

After a perfect matching the two dictionaries may have different slot
orders. Restrict each to its permanent columns, retaining its slot order.
This gives the next scale's initial feasible basis or, at the last bit,
an exact terminal certificate.
-/

namespace WMI.GX

variable {E K : Type} [Field K] {r : ℕ}
variable {D D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : E ⊕ Fin r → ℤ} {Δ : ℕ}

/-- Restrict a dictionary to the original column set when no singleton
remains in the basis. Both identities follow by taking submatrices. -/
theorem Dictionary.restrict {b q : Fin r → E} {a : Fin r → E ⊕ Fin r}
    {A : Matrix (Fin r) (E ⊕ Fin r) K}
    (h : Dictionary (copyCols D q) a A) (ha : ∀ i, a i = .inl (b i)) :
    Dictionary D b (A.submatrix id Sum.inl) := by
  have hb : cols (copyCols D q) a = cols D b := by
    ext i j
    simp [cols, ha, copyCols]
  have hi : cols A a = cols (A.submatrix id Sum.inl) b := by
    ext i j
    simp [cols, ha]
  have hm := Matrix.submatrix_mul (cols (copyCols D q) a) A id id
      (Sum.inl : E → E ⊕ Fin r) Function.bijective_id
  rw [h.represents, Matrix.submatrix_id_id, hb] at hm
  exact ⟨hb ▸ h.basis, hm.symm, hi ▸ h.basic⟩

theorem LiveDominates.restrict {b : Fin r → E} {a : Fin r → E ⊕ Fin r}
    {A : Matrix (Fin r) (E ⊕ Fin r) K} (h : LiveDominates A a x)
    (ha : ∀ i, a i = .inl (b i)) :
    Dominates (A.submatrix id Sum.inl) b (x ∘ Sum.inl) := by
  intro i e _ hn
  have hh := h i e hn
  rw [ha i] at hh
  exact hh

/-- A perfect matching at an arbitrary digit, not yet an assumption
that weights have reached the final scaled multiples. -/
structure Perfect (D₀ D₁ : Matrix (Fin r) E K) (w : E → ℤ) where
  b : Fin r → E
  π : Equiv.Perm (Fin r)
  A₀ : Matrix (Fin r) E K
  A₁ : Matrix (Fin r) E K
  left : Dictionary D₀ b A₀
  right : Dictionary D₁ (b ∘ π) A₁
  u : E → ℤ
  v : E → ℤ
  dom₀ : Dominates A₀ b u
  dom₁ : Dominates A₁ (b ∘ π) v
  lower : ∀ e, w e - 1 ≤ u e + v e
  equal : ∀ i, u (b i) + v (b i) = w (b i)

theorem Boundary.full_left {D₀ D₁ : Matrix (Fin r) (E ⊕ Fin r) K}
    {s : Boundary D₀ D₁} (h : s.deficit = 0) (i : Fin r) : (s.b₀ i).isLeft = true := by
  have hi : singleFlag (s.b₀ i) ≤ s.deficit :=
    Finset.single_le_sum (f := fun j => singleFlag (s.b₀ j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  cases he : s.b₀ i with
  | inl => rfl
  | inr j =>
    rw [he, h] at hi
    exact False.elim (Nat.not_succ_le_zero 0 hi)

def Boundary.extract {D₀ D₁ : Matrix (Fin r) (E ⊕ Fin r) K} (s : Boundary D₀ D₁)
    (h : s.deficit = 0) (i : Fin r) : E :=
  (s.b₀ i).getLeft (Boundary.full_left h i)

theorem Boundary.left_extract {D₀ D₁ : Matrix (Fin r) (E ⊕ Fin r) K}
    {s : Boundary D₀ D₁} (h : s.deficit = 0) (i : Fin r) :
    s.b₀ i = .inl (s.extract h i) := (Sum.inl_getLeft _ (Boundary.full_left h i)).symm

theorem Boundary.right_extract {D₀ D₁ : Matrix (Fin r) (E ⊕ Fin r) K}
    {s : Boundary D₀ D₁} (h : s.deficit = 0) (i : Fin r) :
    s.b₁ i = .inl ((s.extract h ∘ s.ρ.symm) i) := by
  have ha := s.aligned (s.ρ.symm i)
  rw [Boundary.left_extract h, Equiv.apply_symm_apply] at ha
  generalize s.b₁ i = z at ha ⊢
  cases ha
  rfl

def Prices.finish (p : Prices c s x y Δ) (h : s.deficit = 0) : Perfect D₀ D₁ c.w where
  b := s.extract h
  π := s.ρ.symm
  A₀ := s.A₀.submatrix id Sum.inl
  A₁ := s.A₁.submatrix id Sum.inl
  left := s.left.restrict (Boundary.left_extract h)
  right := s.right.restrict (Boundary.right_extract h)
  u := x ∘ Sum.inl
  v := y ∘ Sum.inl
  dom₀ := p.left.restrict (Boundary.left_extract h)
  dom₁ := p.right.restrict (Boundary.right_extract h)
  lower := p.lower
  equal := fun i => p.matched i _ (Boundary.left_extract h i)

def Perfect.start (D₀ D₁ : Matrix (Fin r) E K) : Perfect (pad D₀) (pad D₁) (fun _ => 0) where
  b := Sum.inr
  π := Equiv.refl _
  A₀ := pad D₀
  A₁ := pad D₁
  left := pad.initial D₀
  right := pad.initial D₁
  u := fun _ => 0
  v := fun _ => 0
  dom₀ := fun _ _ _ _ => le_rfl
  dom₁ := fun _ _ _ _ => le_rfl
  lower := by simp
  equal := by simp

def Perfect.next {w : E → ℤ} (a : Perfect D₀ D₁ w)
    (β : E → ℤ) (hb : ∀ e, -1 ≤ β e ∧ β e ≤ 1) : Scale D₀ D₁ where
  q := a.b
  π := a.π
  A₀ := a.A₀
  A₁ := a.A₁
  left := a.left
  right := a.right
  u := a.u
  v := a.v
  old := w
  w := fun e => 2 * w e + β e
  dom₀ := a.dom₀
  dom₁ := a.dom₁
  lower := a.lower
  equal := a.equal
  digit := fun e => by have := hb e; omega

def Perfect.terminal {w : E → ℤ} (a : Perfect D₀ D₁ w)
    (objective : E → ℤ) (hw : w = scaled r objective) : Terminal D₀ D₁ objective a.b where
  A₀ := a.A₀
  A₁ := a.A₁
  b₁ := a.b ∘ a.π
  σ := a.π
  slots := fun _ => rfl
  x₀ := a.u
  x₁ := a.v
  left := a.left
  right := a.right
  dom₀ := a.dom₀
  dom₁ := a.dom₁
  lower := hw ▸ a.lower
  equal := hw ▸ a.equal

/-- Postcondition for the final matching boundary, without assuming
dominance on stale singleton columns or identical slot orders. -/
theorem Prices.final_decode {c : Scale (pad D₀) (pad D₁)} {s : c.At}
    {x y : (E ⊕ Fin r) ⊕ Fin r → ℤ} (p : Prices c s x y Δ) (h : s.deficit = 0)
    {objective : E → ℤ} {W : ℤ}
    (hw : c.w = scaled r (penalty objective W r))
    (hW : 0 ≤ W) (hc : ∀ e, -W ≤ objective e ∧ objective e ≤ W) :
    Correct D₀ D₁ objective (decode (s.extract h)) :=
  ((p.finish h).terminal _ hw).decode hW hc

end WMI.GX


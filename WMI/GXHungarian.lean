import WMI.GXBudget
import WMI.GXPrice

/-!
# Capped Hungarian adjustment at a matching boundary

For the upper bound one need not *first* prove a finite terminal exists.
Bellman inequalities for saturated labels suffice. If all terminal labels
were the sentinel, exactly the same price update with the sentinel as
threshold would contradict the post-adjustment product bound.
-/

namespace WMI.GX

variable {E K : Type} [Field K] {r : ℕ}

structure Scale (D₀ D₁ : Matrix (Fin r) E K) where
  q : Fin r → E
  π : Equiv.Perm (Fin r)
  A₀ : Matrix (Fin r) E K
  A₁ : Matrix (Fin r) E K
  left : Dictionary D₀ q A₀
  right : Dictionary D₁ (q ∘ π) A₁
  u : E → ℤ
  v : E → ℤ
  old : E → ℤ
  w : E → ℤ
  dom₀ : Dominates A₀ q u
  dom₁ : Dominates A₁ (q ∘ π) v
  lower : ∀ e, old e - 1 ≤ u e + v e
  equal : ∀ i, u (q i) + v (q i) = old (q i)
  digit : ∀ e, 2 * old e - 1 ≤ w e ∧ w e ≤ 2 * old e + 1

variable {D₀ D₁ : Matrix (Fin r) E K}

abbrev Scale.At (c : Scale D₀ D₁) :=
  Boundary (copyCols D₀ c.q) (copyCols D₁ (c.q ∘ c.π))

/-- Price invariants at an actual matching boundary. -/
structure Prices (c : Scale D₀ D₁) (s : c.At) (x y : E ⊕ Fin r → ℤ) (Δ : ℕ) : Prop where
  left : LiveDominates s.A₀ s.b₀ x
  right : LiveDominates s.A₁ s.b₁ y
  lower : ∀ e, c.w e - 1 ≤ x (.inl e) + y (.inl e)
  matched : ∀ i e, s.b₀ i = .inl e → x (.inl e) + y (.inl e) = c.w e
  roots : ∀ i j, s.b₀ i = .inr j → x (.inr j) = 2 * c.u (c.q j) + 1 - Δ
  terminals : ∀ i k, s.b₁ i = .inr k → y (.inr k) = 2 * c.v (c.q (c.π k)) + 1

/-- Bellman inequalities plus agreement on matched mates. On a basic
permanent column the exchange inequality is reflexive (its only
supported slot is itself). No path length or terminal minimum is assumed. -/
structure Bellman (c : Scale D₀ D₁) (s : c.At) (x y : E ⊕ Fin r → ℤ)
    (d₀ d₁ : E ⊕ Fin r → ℕ) : Prop where
  left : ∀ i e, s.A₀ i (.inl e) ≠ 0 →
    (d₀ (.inl e) : ℤ) ≤ d₀ (s.b₀ i) + (x (s.b₀ i) - x (.inl e))
  right : ∀ i e, s.A₁ i (.inl e) ≠ 0 →
    (d₁ (s.b₁ i) : ℤ) ≤ d₁ (.inl e) + (y (s.b₁ i) - y (.inl e))
  mates : ∀ e, (d₁ (.inl e) : ℤ) ≤ d₀ (.inl e) +
    (x (.inl e) + y (.inl e) - c.w e + 1)
  matched : ∀ i e, s.b₀ i = .inl e → d₀ (.inl e) = d₁ (.inl e)
  roots : ∀ i j, s.b₀ i = .inr j → d₀ (.inr j) = 0

def lowerPrice (x : E → ℤ) (d : E → ℕ) (D : ℕ) (a : E) : ℤ := x a - (↑(D - d a) : ℤ)

def raisePrice (y : E → ℤ) (d : E → ℕ) (D : ℕ) (a : E) : ℤ := y a + (↑(D - d a) : ℤ)

variable {c : Scale D₀ D₁} {s : c.At} {x y : E ⊕ Fin r → ℤ} {Δ : ℕ}
variable {d₀ d₁ : E ⊕ Fin r → ℕ}

theorem Prices.budget (p : Prices c s x y Δ) : s.deficit * (Δ + 1) ≤ 5 * r :=
  scale_budget c.left c.right c.u c.v c.old c.w c.dom₀ c.dom₁ c.lower c.equal c.digit
    s x y Δ p.left p.right p.lower p.matched p.roots p.terminals

theorem Prices.adjust (p : Prices c s x y Δ) (h : Bellman c s x y d₀ d₁)
    (D : ℕ) (ht : ∀ i k, s.b₁ i = .inr k → D ≤ d₁ (.inr k)) :
    Prices c s (lowerPrice x d₀ D) (raisePrice y d₁ D) (Δ + D) := by
  constructor
  · intro i e hn
    have := h.left i e hn
    have := p.left i e hn
    unfold lowerPrice
    omega
  · intro i e hn
    have := h.right i e hn
    have := p.right i e hn
    unfold raisePrice
    omega
  · intro e
    have := h.mates e
    have := p.lower e
    unfold lowerPrice raisePrice
    omega
  · intro i e he
    have := h.matched i e he
    have := p.matched i e he
    unfold lowerPrice raisePrice
    omega
  · intro i j hj
    have := h.roots i j hj
    have := p.roots i j hj
    unfold lowerPrice
    omega
  · intro i k hk
    have := ht i k hk
    have := p.terminals i k hk
    unfold raisePrice
    omega

/-- The sentinel 5r+1 cannot be the least current terminal distance.
This follows from price feasibility and the current dictionaries, not an
assumed nonempty path or a graph-reachability oracle. -/
theorem Prices.below_sentinel (p : Prices c s x y Δ) (h : Bellman c s x y d₀ d₁)
    (hd : 0 < s.deficit) : ∃ i k, s.b₁ i = .inr k ∧ d₁ (.inr k) < 5 * r + 1 := by
  by_contra hn
  have ht (i k : Fin r) (he : s.b₁ i = .inr k) : 5*r+1 ≤ d₁ (.inr k) :=
    le_of_not_gt (fun hlt => hn ⟨i,k,he,hlt⟩)
  have hb := (p.adjust h (5*r+1) ht).budget
  have hh := Nat.mul_le_mul_right (Δ + (5 * r + 1) + 1) hd
  rw [Nat.one_mul] at hh
  omega

/-- At Double all ordinary labels are free, including formerly basic ones.
Only the price of each still-occupied singleton is included in the budget. -/
def Scale.initial (c : Scale D₀ D₁) : c.At where
  b₀ := Sum.inr
  b₁ := Sum.inr
  A₀ := pad c.A₀
  A₁ := pad c.A₁
  left := c.left.double
  right := c.right.double
  ρ := Equiv.refl _
  aligned := fun i => .single i i

theorem Scale.initial_prices (c : Scale D₀ D₁) :
    Prices c c.initial (doubled c.u c.q) (doubled c.v (c.q ∘ c.π)) 0 := by
  constructor
  · intro i e hn
    exact c.left.double_dom c.dom₀ i (.inl e) (by simp) hn
  · intro i e hn
    exact c.right.double_dom c.dom₁ i (.inl e) (by simp) hn
  · intro e
    have := c.lower e
    have := (c.digit e).2
    simp only [doubled, Sum.elim_inl]
    omega
  · simp [Scale.initial]
  · simp [Scale.initial, doubled]
  · simp [Scale.initial, doubled]

theorem Scale.initial_deficit (c : Scale D₀ D₁) : c.initial.deficit = r := by
  simp [Boundary.deficit, Scale.initial, singleFlag]

end WMI.GX


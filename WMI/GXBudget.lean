import WMI.GXPivot

/-!
# Price potentials and reachability

Each slot either has matched permanent labels on both sides (allowing
a permutation of the slot order), or carries a surviving singleton on each
side. A determinant transversal proves both the numeric budget and the
impossibility of a separating cut when a common basis exists.
-/
namespace WMI.GX

variable {E K : Type} [Field K] {r : ℕ}

/-- An aligned pair of slots is either a shared ordinary label or two
(possibly different) singletons. -/
inductive Aligned : E ⊕ Fin r → E ⊕ Fin r → Prop
  | pair (e : E) : Aligned (.inl e) (.inl e)
  | single (j k : Fin r) : Aligned (.inr j) (.inr k)

structure Boundary (D₀ D₁ : Matrix (Fin r) (E ⊕ Fin r) K) where
  b₀ : Fin r → E ⊕ Fin r
  b₁ : Fin r → E ⊕ Fin r
  A₀ : Matrix (Fin r) (E ⊕ Fin r) K
  A₁ : Matrix (Fin r) (E ⊕ Fin r) K
  left : Dictionary D₀ b₀ A₀
  right : Dictionary D₁ b₁ A₁
  ρ : Equiv.Perm (Fin r)
  aligned : ∀ i, Aligned (b₀ i) (b₁ (ρ i))

def singleFlag : E ⊕ Fin r → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- Current dominance is required only on permanent columns. The prices
of singleton copies removed in earlier pivots are immaterial. -/
def LiveDominates (A : Matrix (Fin r) (E ⊕ Fin r) K) (b : Fin r → E ⊕ Fin r)
    (x : E ⊕ Fin r → ℤ) : Prop :=
  ∀ i e, A i (.inl e) ≠ 0 → x (.inl e) ≤ x (b i)

theorem Dictionary.live_dom {D A : Matrix (Fin r) (E ⊕ Fin r) K}
    {b : Fin r → E ⊕ Fin r} {x : E ⊕ Fin r → ℤ} (h : Dictionary D b A)
    (hd : ∀ i e, (∀ j, b j ≠ .inl e) → A i (.inl e) ≠ 0 → x (.inl e) ≤ x (b i)) :
    LiveDominates A b x := by
  intro i e hn
  by_cases he : ∃ j, b j = .inl e
  · obtain ⟨j, hj⟩ := he
    rw [← hj] at hn ⊢
    by_cases hij : i = j
    · subst j; exact le_rfl
    · exact False.elim (hn ((h.basic_entry i j).trans (ite_eq_right hij)))
  · exact hd i e (fun j hj => he ⟨j,hj⟩) hn

theorem Dictionary.permanent_price {D A : Matrix (Fin r) (E ⊕ Fin r) K}
    {b : Fin r → E ⊕ Fin r} {x : E ⊕ Fin r → ℤ} {q : Fin r → E}
    (h : Dictionary D b A) (hd : LiveDominates A b x)
    (hq : (cols D (Sum.inl ∘ q)).det ≠ 0) :
    total x (Sum.inl ∘ q) ≤ total x b := by
  obtain ⟨σ, hs⟩ := h.transversal hq
  calc
    total x (Sum.inl ∘ q) ≤ ∑ i, x (b (σ i)) :=
      Finset.sum_le_sum (fun i _ => hd _ _ (hs i))
    _ = total x b := Equiv.sum_comp σ (fun j => x (b j))

namespace Boundary

variable {D₀ D₁ : Matrix (Fin r) (E ⊕ Fin r) K}
variable (s : Boundary D₀ D₁)

def deficit : ℕ := ∑ i, singleFlag (s.b₀ i)

def value (x y : E ⊕ Fin r → ℤ) : ℤ := total x s.b₀ + total y s.b₁

theorem value_sum (x y : E ⊕ Fin r → ℤ) :
    s.value x y = ∑ i, (x (s.b₀ i) + y (s.b₁ (s.ρ i))) := by
  rw [Finset.sum_add_distrib, Equiv.sum_comp s.ρ (fun j => y (s.b₁ j))]
  rfl

/-- Compare any permanent common basis against the two actual dictionaries. -/
theorem lower (q : Fin r → E) (hq : CommonBasis D₀ D₁ (Sum.inl ∘ q))
    (x y : E ⊕ Fin r → ℤ)
    (hx : LiveDominates s.A₀ s.b₀ x) (hy : LiveDominates s.A₁ s.b₁ y)
    (w : E → ℤ) (err : ℤ) (h : ∀ e, w e - err ≤ x (.inl e) + y (.inl e)) :
    total w q - r * err ≤ s.value x y := by
  refine le_trans ?_ (add_le_add (s.left.permanent_price hx hq.1) (s.right.permanent_price hy hq.2))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (q i))
  simpa [total, Finset.sum_sub_distrib, Finset.sum_add_distrib, nsmul_eq_mul] using ht

/-- A deficient search cannot end with a reachability cut as follows.
A reachable left vertex has potential -1, a reachable right vertex +1.
The conditions are arc closure: left/right exchanges, free mates, matched
mates (which agree in reachability), and left/right singleton status. -/
theorem no_separation (q : Fin r → E) (hq : CommonBasis D₀ D₁ (Sum.inl ∘ q))
    (hd : 0 < s.deficit)
    (x y : E ⊕ Fin r → ℤ)
    (hx : LiveDominates s.A₀ s.b₀ x) (hy : LiveDominates s.A₁ s.b₁ y)
    (hm : ∀ e, 0 ≤ x (.inl e) + y (.inl e))
    (hp : ∀ i e, s.b₀ i = .inl e → x (.inl e) + y (.inl e) = 0)
    (hl : ∀ i j, s.b₀ i = .inr j → x (.inr j) = -1)
    (hr : ∀ i k, s.b₁ i = .inr k → y (.inr k) = 0) : False := by
  have h₁ := s.lower q hq x y hx hy (fun _ => 0) 0 hm
  have h₂ : s.value x y = -(s.deficit : ℤ) := by
    rw [s.value_sum, deficit, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize he : s.b₀ i = a, hf : s.b₁ (s.ρ i) = b
    have ha := s.aligned i
    rw [he, hf] at ha
    cases ha with
    | pair e => simpa [singleFlag] using hp i e he
    | single j k => simp [hl i j he, hr _ k hf, singleFlag]
  simp [total, h₂] at h₁
  omega

/-- Pure slot-by-slot comparison from the actual history of surviving
singletons. The additional +1 in the product is retained: no unit of
pair error is charged to a singleton slot. -/
theorem slot_bound (x y z t : E ⊕ Fin r → ℤ) (w : E → ℤ) (Δ : ℕ)
    (hinit : ∀ e, w e - 1 ≤ z (.inl e) + t (.inl e))
    (hp : ∀ i e, s.b₀ i = .inl e → x (.inl e) + y (.inl e) = w e)
    (hl : ∀ i j, s.b₀ i = .inr j → x (.inr j) = z (.inr j) - Δ)
    (hr : ∀ i k, s.b₁ i = .inr k → y (.inr k) = t (.inr k)) :
    s.value x y ≤ s.value z t + r - (s.deficit : ℤ) * ((Δ : ℤ) + 1) := by
  have hslot (i : Fin r) :
      x (s.b₀ i) + y (s.b₁ (s.ρ i)) ≤
      z (s.b₀ i) + t (s.b₁ (s.ρ i)) + 1 - (singleFlag (s.b₀ i) : ℤ) * ((Δ : ℤ) + 1) := by
    generalize he : s.b₀ i = a, hf : s.b₁ (s.ρ i) = b
    have ha := s.aligned i
    rw [he, hf] at ha
    cases ha with
    | pair e =>
      simp only [hp i e he, show singleFlag (r := r) (Sum.inl e) = 0 from rfl,
        Nat.cast_zero, zero_mul, sub_zero]
      have := hinit e
      omega
    | single j k =>
      rw [hl i j he, hr _ k hf]
      simp [singleFlag]
      omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hslot i)
  rw [s.value_sum, s.value_sum]
  simpa [deficit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul] using hs

end Boundary

def doubled (u : E → ℤ) (b : Fin r → E) : E ⊕ Fin r → ℤ :=
  Sum.elim (fun e => 2 * u e + 1) (fun j => 2 * u (b j) + 1)

/-- The left slots of the previous matching are q; the right slots are
q ∘ π. New weights have signed next digit in [-1,1]. -/
theorem scale_budget {D₀ D₁ A₀ A₁ : Matrix (Fin r) E K}
    {q : Fin r → E} {π : Equiv.Perm (Fin r)}
    (h₀ : Dictionary D₀ q A₀) (h₁ : Dictionary D₁ (q ∘ π) A₁)
    (u v old w : E → ℤ)
    (hu : Dominates A₀ q u) (hv : Dominates A₁ (q ∘ π) v)
    (hprev : ∀ e, old e - 1 ≤ u e + v e)
    (heq : ∀ i, u (q i) + v (q i) = old (q i))
    (hbit : ∀ e, 2 * old e - 1 ≤ w e ∧ w e ≤ 2 * old e + 1)
    (s : Boundary (copyCols D₀ q) (copyCols D₁ (q ∘ π)))
    (x y : E ⊕ Fin r → ℤ) (Δ : ℕ)
    (hx : LiveDominates s.A₀ s.b₀ x) (hy : LiveDominates s.A₁ s.b₁ y)
    (hcurr : ∀ e, w e - 1 ≤ x (.inl e) + y (.inl e))
    (hp : ∀ i e, s.b₀ i = .inl e → x (.inl e) + y (.inl e) = w e)
    (hl : ∀ i j, s.b₀ i = .inr j → x (.inr j) = 2 * u (q j) + 1 - Δ)
    (hr : ∀ i k, s.b₁ i = .inr k → y (.inr k) = 2 * v (q (π k)) + 1) :
    s.deficit * (Δ + 1) ≤ 5 * r := by
  have hq : CommonBasis D₀ D₁ q := by
    refine ⟨h₀.basis, ?_⟩
    intro hz
    apply h₁.basis
    change ((cols D₁ q).submatrix id π).det = 0
    rw [Matrix.det_permute', hz, mul_zero]
  let z := doubled u q
  let t := doubled v (q ∘ π)
  have hinit (e : E) : w e - 1 ≤ z (.inl e) + t (.inl e) := by
    change w e - 1 ≤ 2 * u e + 1 + (2 * v e + 1)
    have := hprev e
    have := (hbit e).2
    omega
  have hlow := s.lower q hq x y hx hy w 1 hcurr
  have hup := s.slot_bound x y z t w Δ hinit hp hl hr
  have hm : s.value z t ≤ total z Sum.inr + total t Sum.inr :=
    add_le_add (h₀.double.max_price (h₀.double_dom hu) s.left.basis)
      (h₁.double.max_price (h₁.double_dom hv) s.right.basis)
  have hcost : total z Sum.inr + total t Sum.inr ≤ total w q + 3 * r := by
    have ht : total t Sum.inr = ∑ i, (2 * v (q i) + 1) :=
      Equiv.sum_comp π (fun j => 2 * v (q j) + 1)
    rw [ht]
    have hf (i : Fin r) : z (.inr i) + (2 * v (q i) + 1) ≤ w (q i) + 3 := by
      change 2 * u (q i) + 1 + (2 * v (q i) + 1) ≤ _
      have := heq i
      have := (hbit (q i)).1
      omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
    simpa [total, Finset.sum_add_distrib, nsmul_eq_mul, mul_comm] using hsum
  have hfinal : (s.deficit : ℤ) * ((Δ : ℤ) + 1) ≤ 5 * (r : ℤ) := by
    rw [mul_one] at hlow
    omega
  exact_mod_cast hfinal

end WMI.GX


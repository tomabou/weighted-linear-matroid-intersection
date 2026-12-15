import WMI.CostLedger
import WMI.GXScale

/-!
# Constructing the counting interface from priced GX boundaries

The gap, final potential comparison, local path gain, and accepted-cap
bounds of the cost analysis are consequences, not fields, of the trace
below. Still required from a dynamic implementation: generation of these
priced states and of ordered, nonduplicated searches and pivot buffers.
-/

namespace WMI.Cost.Trace
noncomputable section
open Finset

variable {E F : Type} [Field F] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}

/-- Store both endpoint prices in the non-negated convention. Every
exchange on the path is tight, every entering pair is eligible, and
a departing pair is matched. -/
inductive Tight (w : E → ℤ) (x y : E ⊕ Fin r → ℤ) :
    (E ⊕ Fin r) → (E ⊕ Fin r) → List E → List E → Prop where
  | terminal {s t : E ⊕ Fin r} {a : E}
      (hx : x s = x (.inl a)) (hy : y (.inl a) = y t)
      (ha : x (.inl a) + y (.inl a) = w a - 1) : Tight w x y s t [a] []
  | through {s t : E ⊕ Fin r} {a b : E} {ins outs : List E}
      (hx : x s = x (.inl a)) (hy : y (.inl a) = y (.inl b))
      (ha : x (.inl a) + y (.inl a) = w a - 1)
      (hb : x (.inl b) + y (.inl b) = w b)
      (rest : Tight w x y (.inl b) t ins outs) :
      Tight w x y s t (a::ins) (b::outs)

theorem Tight.gain {w : E → ℤ} {x y : E ⊕ Fin r → ℤ} {s t : E ⊕ Fin r}
    {ins outs : List E} (p : Tight w x y s t ins outs) :
    (ins.map w).sum - (outs.map w).sum - ins.length = x s + y t := by
  induction p with
  | terminal hx hy ha => simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil]; omega
  | through hx hy ha hb _ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

structure Snapshot (c : GX.Scale D₀ D₁) where
  state : c.At
  x : E ⊕ Fin r → ℤ
  y : E ⊕ Fin r → ℤ
  Δ : ℕ
  prices : GX.Prices c state x y Δ

theorem Snapshot.gap (s : Snapshot c) : s.state.deficit * s.Δ ≤ 5*r :=
  (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans s.prices.budget

/-- At scale start the old prices together dominate the final perfect
matching in the old coordinates. Comparing this with the digit update
gives one unit per new pair, not one unit per endpoint. -/
theorem last_value (q : Fin r → E) (hq : GX.CommonBasis D₀ D₁ q) (c : GX.Scale D₀ D₁) :
    GX.total c.w q ≤ (∑ i, ((2*c.u (c.q i)+1) + (2*c.v (c.q (c.π i))+1))) + r := by
  have hu := c.left.max_price c.dom₀ hq.1
  have hv := c.right.max_price c.dom₁ hq.2
  have hstep (i : Fin r) : c.w (q i) ≤ 2*c.u (q i)+2*c.v (q i)+3 := by
    have := c.lower (q i)
    have := (c.digit (q i)).2
    omega
  have hsum := sum_le_sum (s := univ) (fun i _ => hstep i)
  simp only [GX.total, Function.comp_apply, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at hu hv hsum ⊢
  linarith

/-- Successful paths in chronological order. Each surviving singleton
is taken once on each side. `flip` records only the set-theoretic change
of matched weight, not a price-based gain or an amortised bound. -/
structure Successes (c : GX.Scale D₀ D₁) where
  atPath : Fin r → Snapshot c
  left : Equiv.Perm (Fin r)
  right : Equiv.Perm (Fin r)
  enter : Fin r → List E
  leave : Fin r → List E
  freeL : ∀ i, ∃ j, (atPath i).state.b₀ j = .inr (left i)
  freeR : ∀ i, ∃ j, (atPath i).state.b₁ j = .inr (right i)
  tight : ∀ i, Tight c.w (atPath i).x (atPath i).y
    (.inr (left i)) (.inr (right i)) (enter i) (leave i)
  remaining : ∀ i, (atPath i).state.deficit = r-i.val
  matched : ℕ → ℤ
  empty : matched 0 = 0
  flip : ∀ i : Fin r, matched (i.val+1) - matched i.val =
    ((enter i).map c.w).sum - ((leave i).map c.w).sum
  last : Fin r → E
  valid : GX.CommonBasis D₀ D₁ last
  final : matched r = GX.total c.w last

namespace Successes
variable (T : Successes c)

def paired (i : Fin r) : ℤ :=
  (2*c.u (c.q (T.left i))+1) + (2*c.v (c.q (c.π (T.right i)))+1)

theorem telescope (i : Fin r) :
    T.matched (i.val+1) - T.matched i.val - (T.enter i).length =
    T.paired i - (T.atPath i).Δ := by
  obtain ⟨j,hj⟩ := T.freeL i
  obtain ⟨k,hk⟩ := T.freeR i
  rw [T.flip, (T.tight i).gain, (T.atPath i).prices.roots j _ hj,
    (T.atPath i).prices.terminals k _ hk]
  unfold paired
  omega

def paths : Paths r where
  matched := T.matched
  before := fun i => if hi : i<r then T.paired ⟨i,hi⟩ else 0
  adjust := fun i => if hi : i<r then (T.atPath ⟨i,hi⟩).Δ else 0
  entering := fun i => if hi : i<r then (T.enter ⟨i,hi⟩).length else 0
  initial := T.empty
  gain := by
    intro i hi
    simp only [dite_eq_left hi]
    exact T.telescope ⟨i,hi⟩
  gap := by
    intro i hi
    have h := (T.atPath ⟨i,hi⟩).gap
    rw [T.remaining] at h
    rw [dite_eq_left hi]
    exact h
  final := by
    rw [T.final, ← sum_fin_eq_sum_range T.paired]
    unfold paired
    rw [sum_add_distrib,
      Equiv.sum_comp T.left (fun j => 2*c.u (c.q j)+1),
      Equiv.sum_comp T.right (fun j => 2*c.v (c.q (c.π j))+1),
      ← sum_add_distrib]
    exact last_value T.last T.valid c

theorem pivot_limit :
    (2:ℝ)*(∑ i : Fin r, ((T.enter i).length : ℝ)) ≤ 12*r*logCharge r := by
  have hh := T.paths.pivots_le
  have he : T.paths.pivots = 2 * ∑ i : Fin r, (T.enter i).length := by
    rw [sum_fin_eq_sum_range]; rfl
  rw [he] at hh
  unfold logCharge
  exact_mod_cast hh
end Successes

/-- State entries for Augment Steps and for the final perfect matching.
No search count or logarithmic loss is assumed. -/
structure Steps (c : GX.Scale D₀ D₁) (n : ℕ) where
  size : ℕ
  rankPos : 0 < r
  width : r ≤ n
  snap : ℕ → Snapshot c
  k : ℕ → ℕ
  tries : ∀ i, Replay r n (k i)
  initial : (snap 0).state.deficit = r
  finish : (snap size).state.deficit = 0
  decrease : ∀ i < size, (snap i).state.deficit = k i + (snap (i+1)).state.deficit
  progress : ∀ i < size, 0 < i → 0 < k i
  adjustment : ∀ i, i+1 < size → (snap i).Δ < (snap (i+1)).Δ

namespace Steps
variable (T : Steps c n)

def scale : Scale r n where
  rankPos := T.rankPos
  width := T.width
  steps := T.size
  deficit := fun i => (T.snap i).state.deficit
  delta := fun i => (T.snap i).Δ
  successes := T.k
  epochs := fun i => (T.tries i).epochs T.rankPos
  start := T.initial
  finish := T.finish
  decrease := T.decrease
  progress := T.progress
  advance := T.adjustment
  gap := fun i _ => (T.snap i).gap

def perfect : GX.Perfect D₀ D₁ c.w := (T.snap T.size).prices.finish T.finish

theorem accepted_mass :
    (∑ i ∈ range T.size, ∑ j ∈ range (T.tries i).count,
      Real.sqrt (((T.tries i).entry j).accepted r n)) ≤ 19*r*logCharge r :=
  T.scale.mass_le

theorem bounds : T.size^2 ≤ 20*r+1 ∧ T.scale.epochCount ≤ 3*r :=
  ⟨T.scale.steps_sq,T.scale.epoch_bound⟩

end Steps
end
end WMI.Cost.Trace


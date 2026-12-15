import WMI.CostStep
import WMI.TensorProfile

/-!
# Reduced scalar run after tensor pruning

The number k of retained labels need not even reach r. The bound for weights,
the penalty, and the length of the digit schedule all refer to the original
input. No full-row-rank assumption is made on the retained matrices.
-/

namespace WMI.Cost.Wide
noncomputable section
open WMI.Contract WMI.TensorPrune WMI.Cost.Trace

variable {F : Type} [Field F] {r n d : ℕ} {a : Problem F r n}
variable {keep : Finset (Fin n)}

abbrev Kept (keep : Finset (Fin n)) := {j : Fin n // j ∈ keep}

def embed (keep : Finset (Fin n)) : Kept keep ⊕ Fin r → Fin n ⊕ Fin r :=
  Sum.map Subtype.val id

abbrev Current (a : Problem F r n) (keep : Finset (Fin n)) (d i : ℕ) :=
  GX.Perfect (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep))
    (goal a d i ∘ embed keep)

def seed (keep : Finset (Fin n)) (ha : a.admissible d) :
    Current a keep d (lengthBits r n d) := by
  unfold Current
  rw [goal_initial ha]
  exact GX.Perfect.start _ _

def next {i : ℕ} (m : Current a keep d (i+1)) :=
  m.next (bit a d i ∘ embed keep) (fun _ => signedBit_range _ _)

theorem next_goal {i : ℕ} (m : Current a keep d (i+1)) :
    (next m).w = goal a d i ∘ embed keep := by
  funext e
  exact signed_step _ i

structure Round {i : ℕ} (m : Current a keep d (i+1)) where
  steps : Steps (next m) (keep.card+r)
  paths : Successes (next m)
  aligned : paths.last = steps.perfect.b
  buffers : Buffers steps.scale paths.paths

def Round.finish {i : ℕ} {m : Current a keep d (i+1)} (R : Round m) :
    Current a keep d i := by
  unfold Current
  rw [← next_goal m]
  exact R.steps.perfect

inductive Chain (a : Problem F r n) (keep : Finset (Fin n)) (d : ℕ) :
    (i : ℕ) → Current a keep d i → Type where
  | done (m : Current a keep d 0) : Chain a keep d 0 m
  | more {i : ℕ} {m : Current a keep d (i+1)} (step : Round m)
      (rest : Chain a keep d i step.finish) : Chain a keep d (i+1) m

namespace Chain
variable {i : ℕ} {m : Current a keep d i}

def finish : {i : ℕ} → {m : Current a keep d i} → Chain a keep d i m → Current a keep d 0
  | _, _, .done p => p
  | _, _, .more _ rest => rest.finish

def answer (c : Chain a keep d i m) :=
  (GX.decode c.finish.b).map (fun h => Subtype.val ∘ h)

theorem correct (ha : a.admissible d)
    (hp : ReplacementProfile a.left a.right a.weight keep) (c : Chain a keep d i m) :
    a.correct c.answer := by
  let W := (((n+2)^d:ℕ):ℤ)
  have hw (j : Kept keep) : -W ≤ (a.weight ∘ Subtype.val) j ∧ (a.weight ∘ Subtype.val) j ≤ W := by
    have := ha.2.2.1 j.val
    unfold W
    simp only [Function.comp_apply]
    omega
  have hz : 0 ≤ W := by unfold W; positivity
  have he : goal a d 0 ∘ embed keep =
      GX.scaled r (GX.penalty (a.weight ∘ Subtype.val) W r) := by
    rw [goal_final]
    funext j
    cases j <;> rfl
  exact hp.liftCorrect ((c.finish.terminal _ he).decode hz hw)

def bill (η : ℝ) : {i : ℕ} → {m : Current a keep d i} → Chain a keep d i m → ℝ
  | _, _, .done _ => 0
  | _, _, .more step rest => ledger step.buffers ((r:ℝ)^η) + rest.bill η

theorem bill_bound (c : Chain a keep d i m) (η : ℝ) :
    c.bill η ≤ i * (286*L r*(((keep.card+r:ℕ):ℝ)*r+Aspect.main (keep.card+r) r η)) := by
  induction c with
  | done => simp [bill]
  | more step rest ih =>
    rw [bill, Nat.cast_succ, add_mul, one_mul, add_comm]
    have ht := ledger_lanes step.buffers η (by norm_num : (0:ℝ) < 1)
    rw [div_one, div_one] at ht
    exact add_le_add ih ht

theorem reduced_bill (ha : a.admissible d) (hk : keep.card ≤ r^2)
    (c : Chain a keep d (lengthBits r n d) (seed keep ha))
    {η : ℝ} (hη : η ≤ 1/2) :
    c.bill η ≤ 1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4 := by
  have hr := ha.1
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : ((keep.card+r:ℕ):ℝ) ≤ 2*(r:ℝ)^2 := by
    have hk' : (keep.card:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast hk
    rw [Nat.cast_add]
    nlinarith
  have he : (r:ℝ)^(3/2+η) ≤ (r:ℝ)^2 := by
    have h' := Real.rpow_le_rpow_of_exponent_le hr' (by linarith : 3/2+η ≤ (2:ℝ))
    norm_num at h'
    exact h'
  have hterm : ((keep.card+r:ℕ):ℝ)*r + Aspect.main (keep.card+r) r η ≤ 4*(r:ℝ)^4 := by
    unfold Aspect.main
    have h1 := mul_le_mul hs he (by positivity) (by positivity)
    have h2 := mul_le_mul hs (show (r:ℝ) ≤ (r:ℝ)^2 by nlinarith) (by positivity) (by positivity)
    linarith
  have hK : (lengthBits r n d:ℝ) ≤ (d+3 : ℝ)* L n := by
    unfold L
    exact_mod_cast lengthBits_le ha.2.1 (d := d)
  have hp := L_pos r
  have hn := L_pos n
  refine (c.bill_bound η).trans ?_
  refine (mul_le_mul hK (mul_le_mul_of_nonneg_left hterm (by positivity : (0:ℝ) ≤ 286*L r))
    (by unfold Aspect.main; positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Chain

/-- One sorted greedy profile gives both a cardinality bound and a valid
lift, with the same selected labels for the two conclusions. -/
theorem profile_run (ha : a.admissible d) (xs : List (Fin n))
    (hs : xs.Pairwise fun i j => a.weight j ≤ a.weight i)
    (hall : ∀ j, j ∈ xs)
    (c : Chain a (select (productColumn a.left a.right) xs ∅) d (lengthBits r n d)
      (seed _ ha)) {η : ℝ} (hη : η ≤ 1/2) :
    a.correct c.answer ∧ c.bill η ≤ 1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4 := by
  exact ⟨c.correct ha (select_profile _ _ _ _ hs hall), c.reduced_bill ha (select_card _ _) hη⟩


/-- Selection is a view on the unchanged cold-prepared tape. The address
for a dummy is n+i, not k+i. In particular the tape can still be read
even when k=0. No re-packing or reduced-width input promise is used. -/
theorem retained_weights {q : ℕ} (e : F → Fin q) (keep : Finset (Fin n))
    (ha : a.admissible d) :
    let p := RAM.compile (Prepare.code d)
    let b := wordBits (Cold.factor p q d (d+6)) n
    let W := (((n+2)^d:ℕ):ℤ)
    ∃ t : RAM.State b,
      RAM.run p (d+23+15*n+8*r) (RAM.word b 0) (Contract.initial (inputWords e a)) = some t ∧
      ∀ j : Kept keep ⊕ Fin r,
        (t.mem (RAM.word b (Cold.scratch r n + Prepare.idx (embed keep j)))).val =
          encodeInt (GX.scaled r (GX.penalty (a.weight ∘ Subtype.val) W r) j) := by
  intro p b W
  obtain ⟨_,_,_,t,ht,_,hw⟩ := Prepare.cold_weights e a d ha.1 ha.2.1 ha.2.2.1
  refine ⟨t, ht, ?_⟩
  intro j
  rw [hw]
  cases j <;> rfl

/-- Every scale maximum remains in signed range at the *original* word
width. Neither the number of retained labels nor their individual ranks
enter the width. -/
theorem retained_price {q : ℕ} (p : RAM.Program) (ha : a.admissible d)
    (P : Prices r (keep.card+r)) (hk : P.scales ≤ lengthBits r n d)
    {i : ℕ} (hi : i ≤ P.scales) {x : ℤ} (hx : x.natAbs ≤ P.maximum i) :
    Signed.Fits (wordBits (Cold.factor p q d (d+6)) n) x := by
  have h := P.polynomial (le_refl (goalBound r ((n+2)^d))) ha.2.1
    (le_refl ((n+2)^d)) hk hi
  apply Signed.fits_scratch
  omega

end
end WMI.Cost.Wide


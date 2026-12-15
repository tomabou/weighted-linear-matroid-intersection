import WMI.CostTrace
import WMI.CostPrepare

/-!
# Connecting exact signed weights, priced boundaries, and the final basis

A `Chain` witnesses all K rounds on the very same represented instance.
Its *construction* by the fast controller is outstanding. In contrast,
the initialization of scaled weights by finite bytecode is unconditional.
-/
namespace WMI.Cost.Trace
open WMI.RAM WMI.Contract WMI.Cold
noncomputable section

variable {F : Type} [Field F] {r n d : ℕ} {a : Problem F r n}

def lengthBits (r n d : ℕ) := (goalBound r ((n+2)^d)).log2+1

theorem lengthBits_le (hr : r ≤ n) :
    lengthBits r n d ≤ (d+3)*logUnit n :=
  scales_le (le_refl _) hr (le_refl _)

def goal (a : Problem F r n) (d i : ℕ) (e : Fin n ⊕ Fin r) : ℤ :=
  signedPrefix (Prepare.padded a d e) i

def bit (a : Problem F r n) (d i : ℕ) (e : Fin n ⊕ Fin r) : ℤ :=
  Reference.signedBit (Prepare.padded a d e) i

abbrev Match (a : Problem F r n) (d i : ℕ) :=
  GX.Perfect (GX.pad a.left) (GX.pad a.right) (goal a d i)

theorem goal_initial (ha : a.admissible d) :
    goal a d (lengthBits r n d) = fun _ => 0 := by
  funext e
  exact prefix_top ((Prepare.padded_bound ha.2.2.1 ha.1 e).trans_lt Nat.lt_log2_self)

omit [Field F] in
theorem goal_final (a : Problem F r n) (d : ℕ) :
    goal a d 0 = Prepare.padded a d := by
  funext e
  exact prefix_zero _

def start (ha : a.admissible d) : Match a d (lengthBits r n d) := by
  unfold Match
  rw [goal_initial ha]
  exact GX.Perfect.start a.left a.right

def round {i : ℕ} (m : Match a d (i+1)) :=
  m.next (bit a d i) (fun _ => signedBit_range _ _)

theorem round_goal {i : ℕ} (m : Match a d (i+1)) : (round m).w = goal a d i := by
  funext e
  exact signed_step _ i

/-- Steps and paths of the current scale, with a common final matching.
Each path contributes equally many entering pivots on each side. -/
structure Round {i : ℕ} (m : Match a d (i+1)) where
  steps : Steps (round m) (n+r)
  paths : Successes (round m)
  aligned : paths.last = steps.perfect.b
  buffers : Buffers steps.scale paths.paths

def Round.finish {i : ℕ} {m : Match a d (i+1)} (R : Round m) : Match a d i :=
  by
    unfold Match
    rw [← round_goal m]
    exact R.steps.perfect

def Round.digit {i : ℕ} {m : Match a d (i+1)} (R : Round m) : DigitTrace r (n+r) :=
  ⟨R.steps.scale,R.paths.paths,R.buffers⟩

/-- The next round starts at the *actual* previous perfect matching.
There is no free choice of a fresh perfect matching per digit. -/
inductive Chain (a : Problem F r n) (d : ℕ) : (i : ℕ) → Match a d i → Type where
  | done (m : Match a d 0) : Chain a d 0 m
  | more {i : ℕ} {m : Match a d (i+1)} (step : Round m)
      (rest : Chain a d i step.finish) : Chain a d (i+1) m

namespace Chain
variable {i : ℕ} {m : Match a d i}

def finish : {i : ℕ} → {m : Match a d i} → Chain a d i m → Match a d 0
  | _, _, .done p => p
  | _, _, .more _ rest => rest.finish

def answer (c : Chain a d i m) := GX.decode c.finish.b

theorem correct (ha : a.admissible d) (c : Chain a d i m) : a.correct c.answer := by
  let W := (((n+2)^d:ℕ):ℤ)
  have hw (j : Fin n) : -W ≤ a.weight j ∧ a.weight j ≤ W := by
    have := ha.2.2.1 j
    unfold W
    omega
  have hz : 0 ≤ W := by unfold W; positivity
  exact (c.finish.terminal (GX.penalty a.weight W r) (goal_final a d)).decode hz hw

/-- Normalized inventory over exactly the scales witnessed by the chain. -/
def bill (η lanes : ℝ) : {i : ℕ} → {m : Match a d i} → Chain a d i m → ℝ
  | _, _, .done _ => 0
  | _, _, .more step rest =>
    ledger step.buffers ((r:ℝ)^η/lanes) + rest.bill η lanes

theorem bill_bound (c : Chain a d i m) (η : ℝ) {lanes : ℝ} (hl : 0 < lanes) :
    c.bill η lanes ≤ i * (286*L r*(((n+r:ℕ):ℝ)*r+Aspect.main (n+r) r η/lanes)) := by
  induction c with
  | done => simp [bill]
  | more step rest ih =>
    rw [bill, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add ih (ledger_lanes step.buffers η hl)

theorem full_bill (ha : a.admissible d) (c : Chain a d (lengthBits r n d) (start ha))
    (η : ℝ) {lanes : ℝ} (hl : 0 < lanes) :
    c.bill η lanes ≤
      572*((d:ℝ)+3)*L r* (L n*((n:ℝ)*r+Aspect.main n r η / lanes)) := by
  have hrr : (r:ℝ) ≤ n := by exact_mod_cast ha.2.1
  have hK : (lengthBits r n d : ℝ) ≤ (d+3 : ℝ)* L n := by
    unfold L
    exact_mod_cast lengthBits_le ha.2.1 (d := d)
  have hn : ((n+r:ℕ):ℝ) ≤ 2 * n := by rw [Nat.cast_add]; linarith
  have hm : Aspect.main (n+r) r η ≤ 2 * Aspect.main n r η := by
    unfold Aspect.main
    rw [← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hg := L_pos r
  have hi : ((n+r:ℕ):ℝ)*r+Aspect.main (n+r) r η/lanes ≤
      2*((n:ℝ)*r+Aspect.main n r η/lanes) := by
    have h' := div_le_div_of_nonneg_right hm hl.le
    rw [mul_div_assoc] at h'
    linarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) r)]
  refine (c.bill_bound η hl).trans ?_
  refine (mul_le_mul hK (mul_le_mul_of_nonneg_left hi (by positivity : (0:ℝ) ≤ 286*L r))
    (by unfold Aspect.main; positivity) (by have := L_pos n; positivity)).trans ?_
  exact le_of_eq (by ring)

end Chain

/-- The weight tape generated by the actual preparation bytecode supplies
every digit used by the chain, including arbitrary many leading zeros. -/
def readBit (value i : ℕ) : ℤ :=
  if !(value/2).testBit i then 0 else if value%2 = 1 then -1 else 1

theorem readBit_encode (x : ℤ) (i : ℕ) :
    readBit (encodeInt x) i = Reference.signedBit x i := by
  have hm : encodeInt x / 2 = x.natAbs := by unfold encodeInt; split <;> omega
  have hn : encodeInt x % 2 = 1 ↔ x < 0 := by unfold encodeInt; split <;> omega
  simp only [readBit, hm, hn, Reference.signedBit]

theorem digit_tape {q : ℕ} (e : F → Fin q) (ha : a.admissible d) :
    let p := compile (Prepare.code d)
    let b := wordBits (factor p q d (d+6)) n
    ∃ t : State b,
      run p (d+23+15*n+8*r) (word b 0) (Contract.initial (inputWords e a)) = some t ∧
      ∀ j : Fin n ⊕ Fin r, ∀ i : ℕ,
        readBit (t.mem (word b (scratch r n + Prepare.idx j))).val i = bit a d i j := by
  intro p b
  obtain ⟨_,_,_,t,ht,_,hw⟩ := Prepare.cold_weights e a d ha.1 ha.2.1 ha.2.2.1
  refine ⟨t,ht,?_⟩
  intro j i
  rw [hw, readBit_encode]
  rfl

end
end WMI.Cost.Trace


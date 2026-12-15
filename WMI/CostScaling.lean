import WMI.Cost
import WMI.Reference
import WMI.Compiler

/-!
Signed binary scaling: connection to Reference.signedBit, a flat Word-RAM
implementation of the per-label digit recurrence, and bounds on all
intermediate digit, weight and price magnitudes. The program below is the
digit kernel, not the surrounding GX solver.
-/
namespace WMI.Cost
open WMI.RAM

def withSign (negative : Bool) (m : ℕ) : ℤ := if negative then -(m : ℤ) else m

def signedPrefix (x : ℤ) (i : ℕ) : ℤ :=
  withSign (decide (x < 0)) (x.natAbs / 2^i)

theorem prefix_zero (x : ℤ) : signedPrefix x 0 = x := by
  simp only [signedPrefix, withSign, pow_zero, Nat.div_one, decide_eq_true_eq]
  split <;> omega

theorem prefix_top {x : ℤ} {t : ℕ} (h : x.natAbs < 2^t) : signedPrefix x t = 0 := by
  simp [signedPrefix, withSign, Nat.div_eq_of_lt h]

theorem mag_step (m i : ℕ) :
    2 * (m / 2^(i+1)) + m / 2^i % 2 = m / 2^i := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.div_add_mod (m / 2^i) 2

theorem signedBit_range (x : ℤ) (i : ℕ) :
    -1 ≤ Reference.signedBit x i ∧ Reference.signedBit x i ≤ 1 := by
  unfold Reference.signedBit
  split
  · omega
  · split <;> omega

/-- A true signed recurrence, including negative inputs and leading zeros. -/
theorem signed_step (x : ℤ) (i : ℕ) :
    2 * signedPrefix x (i+1) + Reference.signedBit x i = signedPrefix x i := by
  have hm := mag_step x.natAbs i
  have hb := Nat.mod_lt (x.natAbs / 2^i) (by decide : 0 < 2)
  by_cases hn : x < 0 <;> by_cases hd : x.natAbs / 2^i % 2 = 1 <;>
    simp only [Reference.signedBit, signedPrefix, withSign, Nat.testBit_eq_decide_div_mod_eq,
      hn, hd, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false] <;>
    omega

theorem signed_fold (x : ℤ) (t : ℕ) :
    (List.range t).reverse.foldl (fun z i => 2*z + Reference.signedBit x i)
      (signedPrefix x t) = x := by
  induction t with
  | zero => exact prefix_zero x
  | succ t ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, signed_step]
    exact ih

theorem signed_reconstruction {x : ℤ} {top : ℕ} (h : x.natAbs ≤ top) :
    (List.range (top.log2 + 1)).reverse.foldl (fun z i => 2*z + Reference.signedBit x i) 0 = x := by
  simpa only [prefix_top (h.trans_lt Nat.lt_log2_self)] using signed_fold x (top.log2+1)

/-- Per-label Double preserves a one-unit free-pair bound. -/
theorem double_feasible {x y w : ℤ} (h : w-1 ≤ x+y) (z : ℤ) (i : ℕ) :
    (2*w + Reference.signedBit z i)-1 ≤ (2*x+1)+(2*y+1) := by
  have := signedBit_range z i
  omega

namespace Digit

/-- Registers: 0 magnitude, 1 number of remaining bits, 2 accumulated
magnitude, 3-4 scratch, 5 sign flag. Memory is untouched. -/
def body : List Op :=
  [.lit 4 1, .alu .sub 1 1 4, .alu .shr 3 0 1, .alu .band 3 3 4,
   .alu .add 2 2 2, .alu .add 2 2 3]

def code : Cmd := .loop 1 (block body)

variable {b : ℕ}

structure AtDigit (s : State b) (x : ℤ) (i : ℕ) : Prop where
  magnitude : (s.reg 0).val = x.natAbs
  remaining : (s.reg 1).val = i
  prefixValue : (s.reg 2).val = x.natAbs / 2^i
  negative : (s.reg 5).val = if x < 0 then 1 else 0
  room : i ≤ b

def read (s : State b) : ℤ :=
  withSign (decide ((s.reg 5).val = 1)) (s.reg 2).val

theorem AtDigit.decode {s : State b} {x : ℤ} {i : ℕ} (h : AtDigit s x i) :
    read s = signedPrefix x i := by
  unfold read signedPrefix
  rw [h.prefixValue, h.negative]
  by_cases hx : x < 0 <;> simp [hx]

theorem dec {v : Word b} {i : ℕ} (hv : v.val = i+1) :
    (Bin.eval .sub v (word b 1)).val = i := by
  have ht := v.isLt
  have hone : 1 < 2^b := by omega
  rw [Bin.eval, word_exact hone, word_val, hv, show i+1 + 2^b - 1 = i + 2^b by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem shifted {v i : Word b} (hi : i.val < b) :
    (Bin.eval .shr v i).val = v.val / 2^i.val := by
  rw [Bin.eval, ite_eq_left hi, Nat.shiftRight_eq_div_pow]
  exact word_exact ((Nat.div_le_self _ _).trans_lt v.isLt)

theorem digit {v : Word b} (hb : 1 < 2^b) :
    (Bin.eval .band v (word b 1)).val = v.val % 2 := by
  rw [Bin.eval, word_exact hb, Nat.and_one_is_mod]
  exact word_exact ((Nat.mod_lt _ (by decide : 0 < 2)).trans_le hb)

theorem append_digit {a d : Word b} {m i : ℕ}
    (ha : a.val = m / 2^(i+1)) (hd : d.val = m / 2^i % 2) (hm : m < 2^b) :
    (Bin.eval .add (Bin.eval .add a a) d).val = m / 2^i := by
  have h : a.val + a.val + d.val = m / 2^i := by
    rw [ha, hd, ← two_mul]
    exact mag_step _ _
  have hlt := (Nat.div_le_self m (2^i)).trans_lt hm
  have h₂ : a.val + a.val < 2^b := by omega
  rw [Bin.eval, Bin.eval, word_exact h₂, h, word_exact hlt]

theorem AtDigit.next {s : State b} {x : ℤ} {i : ℕ} (h : AtDigit s x (i+1)) :
    AtDigit (execute body s) x i := by
  have hd := dec h.remaining
  have hs : (Bin.eval .sub (s.reg 1) (word b 1)).val < b := hd ▸ h.room
  have hb : 1 < 2^b := by have := (s.reg 1).isLt; have := h.remaining; omega
  have hdigit := digit (v := Bin.eval .shr (s.reg 0) (Bin.eval .sub (s.reg 1) (word b 1))) hb
  rw [shifted hs, hd, h.magnitude] at hdigit
  have hm := (s.reg 0).isLt
  rw [h.magnitude] at hm
  exact ⟨h.magnitude, hd, append_digit h.prefixValue hdigit hm, h.negative, by have := h.room; omega⟩

theorem AtDigit.one_step {s : State b} {x : ℤ} {i : ℕ} (h : AtDigit s x (i+1)) :
    read (execute body s) = 2 * read s + Reference.signedBit x i := by
  rw [h.next.decode, h.decode, signed_step]

theorem loop_correct {s : State b} {x : ℤ} {i : ℕ} (h : AtDigit s x i) :
    ∃ t, Exec code s (8*i+1) t ∧ read t = x ∧ t.mem = s.mem := by
  induction i generalizing s with
  | zero =>
    have hz : s.reg 1 = word b 0 := Fin.ext (by simp [h.remaining])
    exact ⟨s, Exec.stop hz, h.decode.trans (prefix_zero x), rfl⟩
  | succ i ih =>
    obtain ⟨t, he, hr, hm⟩ := ih h.next
    have hn : s.reg 1 ≠ word b 0 := by
      intro e
      have := h.remaining
      rw [e, word_val, Nat.zero_mod] at this
      omega
    have hc : Exec (block body) s 6 (execute body s) := block_exec body s
    rw [show 8*(i+1)+1 = 1+6+1+(8*i+1) by omega]
    exact ⟨t, Exec.more hn hc he, hr, hm⟩

theorem compiled {d n : ℕ} {s : State (width (compile code) d n)} {x : ℤ} {i : ℕ}
    (h : AtDigit s x i) :
    ∃ t, run (compile code) (8*i+2) (word _ 0) s = some t ∧ read t = x ∧ t.mem = s.mem := by
  obtain ⟨t, he, hr, hm⟩ := loop_correct h
  exact ⟨t, he.run_uniform, hr, hm⟩

end Digit

/-- Absolute maximum scaled magnitude including identity padding. -/
def goalBound (r W : ℕ) := (r+1)*(2*r*W+1)

variable {r N W d top : ℕ}

theorem label_bound {c : ℤ} (hc : c.natAbs ≤ W) (hr : 0 < r) :
    (((r : ℤ)+1)*c).natAbs ≤ goalBound r W := by
  rw [Int.natAbs_mul]
  have he : ((r : ℤ)+1).natAbs = r+1 := by omega
  rw [he]
  apply Nat.mul_le_mul_left
  nlinarith

theorem dummy_bound (r W : ℕ) :
    (((r : ℤ)+1) * (-(2*(r : ℤ)*W+1))).natAbs = goalBound r W := by
  have he : (2*(r : ℤ)*W+1).natAbs = 2*r*W+1 := by
    exact_mod_cast (show ((2*(r : ℤ)*W+1).natAbs : ℤ) = (2*(r : ℤ)*W+1) from
      Int.natAbs_of_nonneg (by positivity))
  rw [Int.natAbs_mul, Int.natAbs_neg, he, show ((r : ℤ)+1).natAbs = r+1 by omega]
  rfl

theorem goal_poly (hr : r ≤ N) (hw : W ≤ (N+2)^d) :
    goalBound r W ≤ (N+2)^(d+3) := by
  have h1 : 1 ≤ (N+2)^d := Nat.one_le_pow _ _ (by omega)
  have h2 := hw
  have h3 : 2*r+1 ≤ (N+2)^2 := by nlinarith
  have h4 : 2*r*W+1 ≤ (2*r+1)*(N+2)^d := by
    nlinarith [Nat.mul_le_mul_left (2*r) h2]
  unfold goalBound
  calc
    _ ≤ (N+2)*((N+2)^2 * (N+2)^d) :=
      Nat.mul_le_mul (by omega) (h4.trans (Nat.mul_le_mul_right _ h3))
    _ = _ := by rw [pow_add]; ring

theorem scales_le (ht : top ≤ goalBound r W) (hr : r ≤ N) (hw : W ≤ (N+2)^d) :
    top.log2+1 ≤ (d+3)*logUnit N := by
  have h := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := N+2)) (show d+3 ≠ 0 by omega)
  rw [← Nat.pow_mul, Nat.mul_comm] at h
  by_cases he : top = 0
  · subst top
    unfold logUnit
    rw [Nat.mul_add, Nat.mul_one]
    simp; omega
  exact (Nat.log2_lt he).mpr ((ht.trans (goal_poly hr hw)).trans_lt h)

theorem scales_pow (ht : top ≤ goalBound r W) (hr : r ≤ N) (hw : W ≤ (N+2)^d) :
    2^(top.log2+1) ≤ 2*(N+2)^(d+3) := by
  rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  by_cases he : top = 0
  · subst top; change 1 ≤ (N+2)^d.succ.succ.succ; exact Nat.one_le_pow _ _ (by omega)
  exact (Nat.log2_self_le he).trans (ht.trans (goal_poly hr hw))

/-- Enough bits for the full digit schedule, uniformly for every program. -/
theorem top_width (p : Program) (ht : top ≤ goalBound r W) (hr : r ≤ N) (hw : W ≤ (N+2)^d) :
    top.log2 + 1 ≤ width p (d+5) N :=
  (scales_le ht hr hw).trans ((Nat.mul_le_mul_right (logUnit N)
    (show d+3 ≤ d+5+1 by omega)).trans (Nat.le_add_left _ _))

/-- Take the largest absolute price anywhere during scale i+1. The
predecessor can be a copied endpoint; at most one unit edit occurs in
each Step and the total downward/upward adjustment is at most 5r. -/
structure Prices (r n : ℕ) where
  maximum : ℕ → ℕ
  scales : ℕ
  start : maximum 0 = 0
  trace : ℕ → Scale r n
  edit : ℕ → ℤ
  shift : ℕ → ℤ
  origin : ℕ → ℤ
  before : ∀ i < scales, (origin i).natAbs ≤ maximum i
  after : ∀ i < scales, maximum (i+1) = (2*origin i + 1 + shift i + edit i).natAbs
  editCount : ∀ i < scales, (edit i).natAbs ≤ (trace i).steps
  shiftCount : ∀ i < scales, (shift i).natAbs ≤ 5*r

namespace Prices
variable {n : ℕ} (P : Prices r n)

theorem recurrence {i : ℕ} (hi : i < P.scales) :
    P.maximum (i+1) ≤ 2*P.maximum i + 1 + 5*r + (P.trace i).steps := by
  rw [P.after i hi]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (P.editCount i hi))
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (P.shiftCount i hi))
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ le_rfl)
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left 2 (P.before i hi)

theorem magnitude {i : ℕ} (hi : i ≤ P.scales) :
    P.maximum i + 8*r ≤ 8*r*2^i := by
  induction i with
  | zero => simp [P.start]
  | succ i ih =>
    have hr := (P.trace i).rankPos
    have hs := (P.trace i).steps_linear
    have he := P.recurrence hi
    have ha := ih (by omega)
    rw [pow_succ, ← Nat.mul_assoc]
    omega

theorem polynomial (ht : top ≤ goalBound r W) (hr : r ≤ N) (hw : W ≤ (N+2)^d)
    (hk : P.scales ≤ top.log2+1) {i : ℕ} (hi : i ≤ P.scales) :
    P.maximum i ≤ (N+2)^(d+6) := by
  have hm := (P.magnitude hi).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right
    (by decide : 0 < 2) (hi.trans hk)).trans (scales_pow ht hr hw)))
  have ha : 8*r ≤ (N+2)^2 := by nlinarith [sq_nonneg ((N : ℤ)-2)]
  calc
    _ ≤ 8*r*(2*(N+2)^(d+3)) := by omega
    _ ≤ (N+2)^2*((N+2)*(N+2)^(d+3)) :=
      Nat.mul_le_mul ha (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by rw [pow_add, pow_add]; ring

theorem fits (p : Program) (ht : top ≤ goalBound r W) (hr : r ≤ N) (hw : W ≤ (N+2)^d)
    (hk : P.scales ≤ top.log2+1) {i : ℕ} (hi : i ≤ P.scales) :
    P.maximum i < 2 ^ width p (d+5) N :=
  (P.polynomial ht hr hw hk hi).trans_lt (poly_fits p (d+5) N)

end Prices

namespace Digit
/-- Initial register image for a label. The sign is fixed throughout.
This is a register ABI, not an assumption that the output is known. -/
def initial (b : ℕ) (x : ℤ) (k : ℕ) : State b :=
  (((State.start (fun _ => word b 0)).put 0 (word b x.natAbs)).put 1
    (word b k)).put 5 (word b (if x < 0 then 1 else 0))

theorem initial_digit {x : ℤ} {k b : ℕ} (hk : k ≤ b) (hx : x.natAbs < 2^k) (hp : 0 < k) :
    AtDigit (initial b x k) x k := by
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have he : k < 2^b := hk.trans_lt Nat.lt_two_pow_self
  have hs : (if x < 0 then 1 else 0 : ℕ) < 2^b := by split <;> omega
  refine ⟨word_exact (hx.trans_le hb), word_exact he, ?_, word_exact hs, hk⟩
  rw [Nat.div_eq_of_lt hx]
  exact word_exact (by omega)

/-- A concrete bytecode run with a fixed dimension-independent program
and no wraparound. It costs eight instructions per digit plus test/halt. -/
theorem from_zero {x : ℤ} (hx : x.natAbs ≤ top) (ht : top ≤ goalBound r W)
    (hr : r ≤ N) (hw : W ≤ (N+2)^d) :
    let b := width (compile code) (d+5) N
    let k := top.log2+1
    let s := initial b x k
    ∃ t, run (compile code) (8*k+2) (word _ 0) s = some t ∧ read t = x ∧ t.mem = s.mem :=
  compiled (initial_digit (top_width (compile code) ht hr hw)
    (hx.trans_lt Nat.lt_log2_self) (Nat.succ_pos _))

end Digit
end WMI.Cost


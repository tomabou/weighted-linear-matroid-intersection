import WMI.PackedTape
import WMI.Compiler
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Packetized rectangular matrix multiplication

For a scalar trace, each wire initially holds either an explicit constant,
one entry of an input matrix, or nothing. In particular the seed function
cannot compute the answer. Rectangles have p rows, k inner coordinates and
w local columns. A packet comprises L of these rectangles, one per active
lane, sharing the left operand. The final packet may be incomplete.
-/

namespace WMI.Packed.MatrixTape
open WMI.RAM WMI.Packed.Tape

variable {F : Type} {p k w m b n : ℕ}

inductive Input (F : Type) (p k w : ℕ) where
  | blank
  | literal (x : F)
  | left (i : Fin p) (h : Fin k)
  | right (h : Fin k) (j : Fin w)

def Input.read (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F) :
    Input F p k w → Option F
  | .blank => none
  | .literal x => some x
  | .left i h => some (A i h)
  | .right h j => some (B h j)

structure Circuit (F : Type) (p k w m : ℕ) where
  seed : Fin m → Input F p k w
  gates : List (Gate m)
  output : Fin p → Fin w → Fin m

variable [Semiring F]

def Circuit.init (C : Circuit F p k w m)
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F) : Values F m :=
  fun z => Input.read A B (C.seed z)

def Circuit.Correct (C : Circuit F p k w m) : Prop :=
  ∀ (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F) (i : Fin p) (j : Fin w),
    eval (· + ·) (· * ·) C.gates (C.init A B) (C.output i j) = some ((A * B) i j)

def column (off L : ℕ) (j : Fin w) (i : Fin b) := off + j.val * L + i.val

def slice (w : ℕ) (B : Matrix (Fin k) (Fin n) F) (off L : ℕ) (i : Fin b) :
    Matrix (Fin k) (Fin w) F :=
  Matrix.of fun h j => if e : column off L j i < n then B h ⟨column off L j i, e⟩ else 0

theorem slice_mul (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin n) F)
    (off L : ℕ) (i : Fin b) (a : Fin p) (j : Fin w) :
    (A * slice w B off L i) a j =
      if e : column off L j i < n then (A * B) a ⟨column off L j i, e⟩ else 0 := by
  by_cases he : column off L j i < n <;> simp [Matrix.mul_apply, slice, he]

theorem cover {off L z : ℕ} (hL : 0 < L) (hLb : L ≤ b)
    (hlo : off ≤ z) (hhi : z < off + w*L) :
    ∃ (j : Fin w) (i : Fin b), i.val < L ∧ column off L j i = z := by
  have e : (z-off) / L < w := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
  have hl := Nat.mod_lt (z-off) hL
  refine ⟨⟨(z-off)/L, e⟩, ⟨(z-off)%L, hl.trans_le hLb⟩, hl, ?_⟩
  have h := Nat.div_add_mod (z-off) L
  rw [Nat.mul_comm] at h
  simp only [column]
  omega

/-- The compiled flat program is independent of matrix sizes and tape.
Its cost counts the opcode fetches, loops, arithmetic and the final halt.
The theorem does not supply a fast scalar circuit or pay for its generation. -/
theorem packet_run (c : Codec F) (C : Circuit F p k w m) (hc : C.Correct)
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin n) F)
    (off L : ℕ) {pc : ℕ} {s : State b}
    (h : Layout c m b) (ht : Loaded c s pc C.gates) (lo : m * c.symbols.length ≤ pc)
    (hi : pc + 4 * C.gates.length ≤ 2^b) (hp : s.reg 6 = word b pc)
    (hn : s.reg 7 = word b C.gates.length)
    (hspan : (program c (· + ·) (· * ·)).span < 2^b)
    (hin : ∀ i : Fin b, i.val < L → Represents c s i (C.init A (slice w B off L i))) :
    ∃ t, RAM.run (compile (program c (· + ·) (· * ·))) (1 + ticks c C.gates + 1)
        (word b 0) s = some t ∧
      1 + ticks c C.gates + 1 ≤ 3 + C.gates.length * (13 + cost c) ∧
      Preserves c m s t ∧
      ∀ (a : Fin p) (j : Fin w) (i : Fin b), i.val < L →
        Enc c t (base c b (C.output a j)) i
          (if e : column off L j i < n then (A * B) a ⟨column off L j i, e⟩ else 0) := by
  obtain ⟨t, he, hcost, hfr, hv⟩ := program_exec (· + ·) (· * ·) C.gates h ht lo hi hp hn
  refine ⟨t, he.run_compile hspan, by omega, hfr, ?_⟩
  intro a j i ei
  rw [← slice_mul]
  exact hv i _ (hin i ei) _ _ (hc _ _ a j)

/-! ## A constructive reference trace

This trace makes the circuit interface concrete. It is the elementary
three-operation inner loop, *not* the fast recursive multiplication bound.
-/

namespace Elementary

abbrev Cell (p w : ℕ) := Fin p × Fin w
abbrev Label (p k w : ℕ) :=
  ((Fin p × Fin k) ⊕ (Fin k × Fin w)) ⊕ (Cell p w ⊕ Fin 3)

def wires (p k w : ℕ) := (p*k + k*w) + (p*w + 3)

def allocation (p k w : ℕ) : Label p k w ≃ Fin (wires p k w) :=
  ((Equiv.sumCongr
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv)

def left (i : Fin p) (h : Fin k) : Label p k w := .inl (.inl (i, h))
def right (h : Fin k) (j : Fin w) : Label p k w := .inl (.inr (h, j))
def acc (x : Cell p w) : Label p k w := .inr (.inl x)
def aux (z : Fin 3) : Label p k w := .inr (.inr z)

def initial : Label p k w → Input F p k w
  | .inl (.inl (i, h)) => .left i h
  | .inl (.inr (h, j)) => .right h j
  | .inr (.inl _) => .blank
  | .inr (.inr z) => if z = 0 then .literal 0 else .blank

variable (e : Label p k w ≃ Fin m)

def reset (x : Cell p w) : Gate m :=
  ⟨false, e (aux 0), e (aux 0), e (acc x),
    by simp [acc, aux], by simp [acc, aux]⟩

def term (x : Cell p w) (h : Fin k) : List (Gate m) :=
  [⟨true, e (left x.1 h), e (right h x.2), e (aux 1),
    by simp [left, aux], by simp [right, aux]⟩,
   ⟨false, e (acc x), e (aux 1), e (aux 2),
    by simp [acc, aux], by simp [aux]⟩,
   ⟨false, e (aux 0), e (aux 2), e (acc x),
    by simp [acc, aux], by simp [acc, aux]⟩]

def dot (x : Cell p w) : List (Gate m) :=
  reset e x :: (List.finRange k).flatMap (term e x)

def cells (p w : ℕ) : List (Cell p w) :=
  (List.finRange (p*w)).map finProdFinEquiv.symm

def circuit : Circuit F p k w m :=
  ⟨fun v => initial (e.symm v), (cells p w).flatMap (dot e), fun i j => e (acc (i,j))⟩

private theorem cells_mem (x : Cell p w) : x ∈ cells p w :=
  List.mem_map.mpr ⟨finProdFinEquiv x, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

private theorem count {α : Type} (xs : List α) (g : α → List (Gate m)) (n : ℕ)
    (h : ∀ a, (g a).length = n) : (xs.flatMap g).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem circuit_length : (circuit (F := F) e).gates.length = p*w*(k*3 + 1) := by
  have hd (x : Cell p w) : (dot e x).length = k*3 + 1 := by
    rw [dot, List.length_cons, count _ (term e x) 3 (fun _ => rfl), List.length_finRange]
  change ((cells p w).flatMap (dot e)).length = _
  rw [count _ _ _ hd]
  simp [cells]

variable (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F)

private structure Good (v : Values F m) : Prop where
  z : v (e (aux 0)) = some 0
  a : ∀ i h, v (e (left i h)) = some (A i h)
  b : ∀ h j, v (e (right h j)) = some (B h j)

private theorem good_init : Good e A B ((circuit e).init A B) := by
  constructor <;> intros <;> simp [Circuit.init, circuit, initial, Input.read, aux, left, right]

private theorem term_run (x : Cell p w) (h : Fin k) {v : Values F m}
    (hg : Good e A B v) {a : F} (ha : v (e (acc x)) = some a) :
    let t := eval (· + ·) (· * ·) (term e x h) v
    Good e A B t ∧ t (e (acc x)) = some (a + A x.1 h * B h x.2) ∧
      ∀ y : Cell p w, y ≠ x → t (e (acc y)) = v (e (acc y)) := by
  obtain ⟨hz, hl, hr⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intros <;>
      simp [eval, term, Gate.step, left, right, aux, acc] at *
    · exact hz
    · apply hl
    · apply hr
  · simp [eval, term, Gate.step, Gate.op, left, right, aux, acc] at *
    rw [ha, hz, hl, hr]
    simp
  · intro y hy
    simp [eval, term, Gate.step, aux, acc, hy]

private theorem terms_run (x : Cell p w) (hs : List (Fin k)) {v : Values F m}
    (hg : Good e A B v) {a : F} (ha : v (e (acc x)) = some a) :
    let t := eval (· + ·) (· * ·) (hs.flatMap (term e x)) v
    Good e A B t ∧
      t (e (acc x)) = some (a + (hs.map (fun h => A x.1 h * B h x.2)).sum) ∧
      ∀ y : Cell p w, y ≠ x → t (e (acc y)) = v (e (acc y)) := by
  induction hs generalizing v a with
  | nil => simpa [eval] using And.intro hg ha
  | cons h hs ih =>
    obtain ⟨h₁, h₂, h₃⟩ := term_run e A B x h hg ha
    obtain ⟨h₄, h₅, h₆⟩ := ih h₁ h₂
    simp only [eval, List.flatMap_cons, List.foldl_append, List.map_cons, List.sum_cons,
      ← add_assoc]
    exact ⟨h₄, h₅, fun y hy => (h₆ y hy).trans (h₃ y hy)⟩

private theorem dot_run (x : Cell p w) {v : Values F m} (hg : Good e A B v) :
    let t := eval (· + ·) (· * ·) (dot e x) v
    Good e A B t ∧ t (e (acc x)) = some ((A * B) x.1 x.2) ∧
      ∀ y : Cell p w, y ≠ x → t (e (acc y)) = v (e (acc y)) := by
  let u := (reset e x).step (· + ·) (· * ·) v
  have hg' : Good e A B u := by
    obtain ⟨hz, hl, hr⟩ := hg
    constructor <;> intros <;> simp [u, Gate.step, reset, left, right, aux, acc] at *
    · exact hz
    · apply hl
    · apply hr
  have ha : u (e (acc x)) = some 0 := by simp [u, Gate.step, reset, Gate.op, hg.z]
  obtain ⟨h₁, h₂, h₃⟩ := terms_run e A B x (List.finRange k) hg' ha
  refine ⟨h₁, ?_, ?_⟩
  · rw [zero_add, ← List.sum_toFinset _ (List.nodup_finRange k), List.toFinset_finRange] at h₂
    rw [Matrix.mul_apply]
    exact h₂
  · intro y hy
    exact (h₃ y hy).trans (by simp [u, Gate.step, reset, acc, hy])

private theorem cells_run (xs : List (Cell p w)) {v : Values F m} (hg : Good e A B v) :
    let t := eval (· + ·) (· * ·) (xs.flatMap (dot e)) v
    ∀ y : Cell p w, t (e (acc y)) =
      if y ∈ xs then some ((A * B) y.1 y.2) else v (e (acc y)) := by
  induction xs generalizing v with
  | nil => simp [eval]
  | cons x xs ih =>
    obtain ⟨h₁, h₂, h₃⟩ := dot_run e A B x hg
    dsimp only
    intro y
    have hstep := ih h₁ y
    simp only [eval] at hstep
    simp only [eval, List.flatMap_cons, List.foldl_append, List.mem_cons]
    rw [hstep]
    by_cases hx : y = x
    · subst y
      split
      · simp
      · simpa [eval] using h₂
    · have h₄ := h₃ y hx
      simp only [eval] at h₄
      simp [hx, h₄]

theorem correct : (circuit (F := F) e).Correct := by
  intro A B i j
  have h := cells_run e A B (cells p w) (good_init e A B) (i, j)
  rw [ite_eq_left (cells_mem (i, j))] at h
  exact h

theorem generated (F : Type) [Semiring F] (p k w : ℕ) :
    ∃ C : Circuit F p k w (wires p k w), C.Correct ∧ C.gates.length = p*w*(k*3 + 1) :=
  ⟨circuit (allocation p k w), correct _, circuit_length _⟩

end Elementary

end WMI.Packed.MatrixTape

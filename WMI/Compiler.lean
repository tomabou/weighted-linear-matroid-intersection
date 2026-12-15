import WMI.Machine

/-!
# Compilation into a flat program, including control-flow charges

This file connects the compositional judgement `Exec` to a deterministic
interpreter for absolute-address bytecode. A counted run succeeds iff its
*last* instruction is the first halt. The program counter is itself a word.
Program fetch is indexed in fixed, immutable code, disjoint from data memory.
-/
namespace WMI.RAM

variable {b : Nat}

inductive Instr where
  | scalar (o : Op)
  | jz (r : Reg) (target : Nat)
  | jump (target : Nat)
  | halt
  deriving Repr, DecidableEq

abbrev Program := List Instr

/-- Run exactly `fuel` instructions, including the halt. An invalid PC,
early halt or insufficient fuel is rejected. Fetch indexes fixed code. -/
def run (p : Program) : Nat → Word b → State b → Option (State b)
  | 0, _, _ => none
  | fuel + 1, pc, s =>
      match p[pc.val]? with
      | none => none
      | some (.scalar o) => run p fuel (word b (pc.val + 1)) (o.exec s)
      | some (.jz r target) =>
          run p fuel (word b (if s.reg r = word b 0 then target else pc.val + 1)) s
      | some (.jump target) => run p fuel (word b target) s
      | some .halt => if fuel = 0 then some s else none

theorem run_unique {p : Program} {m n : Nat} {pc : Word b} {s t u : State b}
    (h : run p m pc s = some t) (g : run p n pc s = some u) :
    m = n ∧ t = u := by
  induction m generalizing n pc s with
  | zero => simp [run] at h
  | succ m ih =>
    cases n with
    | zero => simp [run] at g
    | succ n =>
      rw [run] at h g
      cases he : p[pc.val]? with
      | none => simp [he] at h
      | some z =>
        rw [he] at h g
        cases z with
        | halt =>
          simp at h g
          grind
        | scalar _ | jz _ _ | jump _ =>
          exact ⟨congrArg Nat.succ (ih h g).1, (ih h g).2⟩

def Cmd.span : Cmd → Nat
  | .skip => 0
  | .op _ => 1
  | .seq c d => c.span + d.span
  | .branch _ c d => 1 + c.span + 1 + d.span
  | .loop _ c => 1 + c.span + 1

def Cmd.emit : Cmd → Nat → Program
  | .skip, _ => []
  | .op o, _ => [.scalar o]
  | .seq c d, i => c.emit i ++ d.emit (i + c.span)
  | .branch r c d, i =>
     [.jz r (i + 1 + c.span + 1)] ++
       (c.emit (i + 1) ++ ([.jump (i + 1 + c.span + 1 + d.span)] ++
         d.emit (i + 1 + c.span + 1)))
  | .loop r c, i =>
     [.jz r (i + 1 + c.span + 1)] ++ (c.emit (i + 1) ++ [.jump i])

@[simp] theorem Cmd.emit_length (c : Cmd) (i : Nat) : (c.emit i).length = c.span := by
  induction c generalizing i <;> simp_all [Cmd.emit, Cmd.span] <;> omega

def compile (c : Cmd) : Program := c.emit 0 ++ [.halt]

@[simp] theorem compile_length (c : Cmd) : (compile c).length = c.span + 1 := by
  simp [compile]

/-- An extensional slice of a code array. -/
def Slice (p : Program) (i : Nat) (xs : Program) : Prop :=
  ∀ (j : Nat) (x : Instr), xs[j]? = some x → p[i+j]? = some x

namespace Slice
variable {p xs ys : Program} {i : Nat}

theorem self (p : Program) : Slice p 0 p := by
  intro j x h
  simpa using h

theorem left (h : Slice p i (xs ++ ys)) : Slice p i xs := by
  intro j x hx
  have hj : j < xs.length := (List.getElem?_eq_some_iff.mp hx).choose
  apply h _ _
  rw [List.getElem?_append_left hj, hx]

theorem right (h : Slice p i (xs ++ ys)) : Slice p (i + xs.length) ys := by
  intro j x hx
  rw [Nat.add_assoc]
  apply h _ _
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hx]

theorem one {x : Instr} (h : Slice p i [x]) : p[i]? = some x :=
  h 0 x rfl
end Slice

/-- A straight segment consumes its stated charge in front of *any* continuation. -/
def Segment (p : Program) (i : Nat) (s : State b) (n j : Nat) (t : State b) : Prop :=
  ∀ k, run p (n+k) (word b i) s = run p k (word b j) t

namespace Segment
variable {p : Program} {i j k m n : Nat} {s t u : State b}

theorem refl (p : Program) (i : Nat) (s : State b) : Segment p i s 0 i s := by
  intro l
  simp

theorem trans (h : Segment p i s m j t) (g : Segment p j t n k u) :
    Segment p i s (m+n) k u := by
  intro l
  rw [Nat.add_assoc, h, g]

theorem scalar {o : Op} (h : Slice p i [.scalar o]) (fit : i < 2^b) :
    Segment p i s 1 (i+1) (o.exec s) := by
  intro l
  rw [Nat.add_comm, run, word_exact fit, h.one]

theorem jz {r : Reg} (h : Slice p i [.jz r j]) (fit : i < 2^b)
    (v : s.reg r = word b 0) : Segment p i s 1 j s := by
  intro l
  rw [Nat.add_comm, run, word_exact fit, h.one]
  simp [v]

theorem jnz {r : Reg} (h : Slice p i [.jz r j]) (fit : i < 2^b)
    (v : s.reg r ≠ word b 0) : Segment p i s 1 (i+1) s := by
  intro l
  rw [Nat.add_comm, run, word_exact fit, h.one]
  simp [v]

theorem jump (h : Slice p i [.jump j]) (fit : i < 2^b) : Segment p i s 1 j s := by
  intro l
  rw [Nat.add_comm, run, word_exact fit, h.one]

end Segment

/-- Structural compiler correctness, valid at any code location and with
unrelated instructions on either side. No uncharged tests or jumps. -/
theorem Exec.segment {p : Program} {i n : Nat} {c : Cmd} {s t : State b}
    (h : Exec c s n t) (code : Slice p i (c.emit i)) (fit : i + c.span < 2^b) :
    Segment p i s n (i+c.span) t := by
  induction h generalizing i with
  | skip => exact Segment.refl _ _ _
  | op => exact Segment.scalar code (by omega)
  | @seq c d s t u k l _ _ ih ig =>
    rw [Cmd.emit] at code
    rw [Cmd.span] at fit ⊢
    have hd := code.right
    rw [Cmd.emit_length] at hd
    rw [← Nat.add_assoc]
    exact (ih code.left (by omega)).trans (ig hd (by omega))
  | @yes r c d s t k v _ ih =>
    rw [Cmd.emit] at code
    rw [Cmd.span] at fit ⊢
    have iter := code.right
    rw [List.length_singleton] at iter
    have go := iter.right.left
    rw [Cmd.emit_length] at go
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact ((Segment.jnz code.left (by omega) v).trans
      (ih iter.left (by omega))).trans (Segment.jump go (by omega))
  | @no r c d s t k v _ ih =>
    rw [Cmd.emit] at code
    rw [Cmd.span] at fit ⊢
    have hd := code.right.right.right
    rw [List.length_singleton, Cmd.emit_length, List.length_singleton] at hd
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
    exact (Segment.jz code.left (by omega) v).trans (ih hd (by omega))
  | @stop r c s v =>
    rw [Cmd.emit] at code
    rw [Cmd.span] at fit ⊢
    rw [← Nat.add_assoc, ← Nat.add_assoc]
    exact Segment.jz code.left (by omega) v
  | @more r c s t u k l v _ _ ih ig =>
    have again := ig code fit
    rw [Cmd.emit] at code
    rw [Cmd.span] at fit
    have iter := code.right
    rw [List.length_singleton] at iter
    have go := iter.right
    rw [Cmd.emit_length] at go
    exact (((Segment.jnz code.left (by omega) v).trans
      (ih iter.left (by omega))).trans (Segment.jump go (by omega))).trans again

theorem Exec.run_compile {c : Cmd} {s t : State b} {n : Nat}
    (h : Exec c s n t) (fit : c.span < 2^b) :
    run (compile c) (n+1) (word b 0) s = some t := by
  have code : Slice (compile c) 0 (c.emit 0 ++ [.halt]) := Slice.self _
  have endpc := code.right
  rw [Cmd.emit_length, Nat.zero_add] at endpc
  rw [h.segment code.left (by omega) 1, Nat.zero_add, run, word_exact fit, endpc.one]
  rfl


@[simp] theorem block_span (xs : List Op) : (block xs).span = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [block, Cmd.span, ih, Nat.add_comm]

theorem run_block (xs : List Op) (s : State b) (fit : xs.length < 2^b) :
    run (compile (block xs)) (xs.length+1) (word b 0) s = some (execute xs s) :=
  (block_exec xs s).run_compile (by rwa [block_span])

/-! ## The width can be fixed uniformly before inputs are known. -/

/-- Largest constant stored by the instruction, not counting register
numbers (all register numbers lie below 256). -/
def Instr.immediate : Instr → Nat
  | .scalar (.lit _ k) | .jz _ k | .jump k => k
  | _ => 0

def peak : Program → Nat
  | [] => 255
  | z :: zs => max z.immediate (peak zs)

theorem peak_le (p : Program) : 255 ≤ peak p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem immediate_le {p : Program} {z : Instr} (h : z ∈ p) : z.immediate ≤ peak p := by
  induction p with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hg
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hg) (Nat.le_max_right _ _)

/-- Width constant depends solely on the text of the *fixed* program. -/
def overhead (p : Program) : Nat := (max p.length (peak p)).log2 + 1

def logUnit (n : Nat) : Nat := (n+2).log2 + 1

/-- `d` covers a polynomial bound on all required magnitudes. -/
def width (p : Program) (d n : Nat) : Nat := overhead p + (d+1) * logUnit n

theorem width_bounds (p : Program) (d n : Nat) :
    logUnit n ≤ width p d n ∧ width p d n ≤ (overhead p + (d+1)) * logUnit n := by
  unfold width
  have h : overhead p ≤ overhead p * logUnit n := by
    rw [logUnit, Nat.mul_add, Nat.mul_one]; omega
  rw [Nat.add_mul (overhead p) (d+1), Nat.succ_mul]
  omega

theorem text_fits (p : Program) (d n : Nat) :
    max p.length (peak p) < 2 ^ width p d n := by
  apply Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := max p.length (peak p)))
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)

theorem span_fits (c : Cmd) (d n : Nat) : c.span < 2 ^ width (compile c) d n := by
  have h := text_fits (compile c) d n
  rw [compile_length] at h
  omega

theorem constants_fit {z : Instr} {p : Program} (h : z ∈ p) (d n : Nat) :
    z.immediate < 2 ^ width p d n ∧ 255 < 2 ^ width p d n := by
  have := immediate_le h
  have := peak_le p
  have := text_fits p d n
  omega

theorem poly_fits (p : Program) (d n : Nat) : (n+2)^(d+1) < 2 ^ width p d n := by
  have h := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := n+2)) (Nat.succ_ne_zero d)
  rw [← Nat.pow_mul, Nat.mul_comm] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

/-- All `Exec` derivations transfer at the same fixed logarithmic width.
This theorem concerns the compiler; it does not assert termination. -/
theorem Exec.run_uniform {c : Cmd} {d n k : Nat}
    {s t : State (width (compile c) d n)} (h : Exec c s k t) :
    run (compile c) (k+1) (word _ 0) s = some t := h.run_compile (span_fits c d n)

/-! ## Flattening a bank and three indices. -/
namespace Address

def digit (m a x : Nat) := a*m + x

theorem digit_lt {m a x u : Nat} (ha : a < u) (hx : x < m) :
    digit m a x < u*m := by
  have h := Nat.mul_le_mul_right m ha
  rw [Nat.succ_mul] at h
  unfold digit
  omega

theorem digit_inj {m a c x y : Nat} (hx : x < m) (hy : y < m)
    (h : digit m a x = digit m c y) : a = c ∧ x = y := by
  have hp : 0 < m := by omega
  have q := congrArg (· / m) h
  unfold digit at q h
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hx,
      Nat.add_comm (c * m), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy] at q
  have ha : a = c := by omega
  subst c
  omega

variable {m : Nat}

def index (a i j k : Fin m) : Nat := digit m (digit m (digit m a.val i.val) j.val) k.val

theorem index_lt (a i j k : Fin m) : index a i j k < m^4 := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  exact digit_lt (digit_lt (digit_lt a.isLt i.isLt) j.isLt) k.isLt

theorem index_inj {a i j k c x y z : Fin m} (h : index a i j k = index c x y z) :
    a = c ∧ i = x ∧ j = y ∧ k = z := by
  obtain ⟨h₁, hk⟩ := digit_inj k.isLt z.isLt h
  obtain ⟨h₂, hj⟩ := digit_inj j.isLt y.isLt h₁
  obtain ⟨ha, hi⟩ := digit_inj i.isLt x.isLt h₂
  exact ⟨Fin.ext ha, Fin.ext hi, Fin.ext hj, Fin.ext hk⟩

def addr (b : Nat) (a i j k : Fin m) : Word b := word b (index a i j k)

theorem addr_val (fit : m^4 ≤ 2^b) (a i j k : Fin m) :
    (addr b a i j k).val = index a i j k :=
  word_exact (Nat.lt_of_lt_of_le (index_lt _ _ _ _) fit)

theorem addr_inj {a i j k c x y z : Fin m} (fit : m^4 ≤ 2^b)
    (h : addr b a i j k = addr b c x y z) : a = c ∧ i = x ∧ j = y ∧ k = z := by
  apply index_inj
  rw [← addr_val fit a i j k, ← addr_val fit c x y z, h]

/-- r0 = radix, r1 = bank, r2..4 = three indices, r5 = output.
No metadata lookup, dynamic allocation or hidden multidimensional access. -/
def code : List Op :=
  [.alu .mul 5 1 0, .alu .add 5 5 2, .alu .mul 5 5 0,
   .alu .add 5 5 3, .alu .mul 5 5 0, .alu .add 5 5 4]

theorem digit_exec (a m x : Nat) :
    Bin.eval .add (Bin.eval .mul (word b a) (word b m)) (word b x) = word b (digit m a x) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, digit, ← Nat.mul_mod, ← Nat.add_mod]

theorem code_addr (s : State b) (a i j k : Fin m)
    (hr : s.reg 0 = word b m) (ha : s.reg 1 = word b a.val)
    (hi : s.reg 2 = word b i.val) (hj : s.reg 3 = word b j.val)
    (hk : s.reg 4 = word b k.val) :
    (execute code s).reg 5 = addr b a i j k := by
  change Bin.eval .add (Bin.eval .mul (Bin.eval .add (Bin.eval .mul
    (Bin.eval .add (Bin.eval .mul (s.reg 1) (s.reg 0)) (s.reg 2))
    (s.reg 0)) (s.reg 3)) (s.reg 0)) (s.reg 4) = _
  rw [hr, ha, hi, hj, hk, digit_exec, digit_exec, digit_exec]
  rfl

theorem code_load (s : State b) (a i j k : Fin m)
    (hr : s.reg 0 = word b m) (ha : s.reg 1 = word b a.val)
    (hi : s.reg 2 = word b i.val) (hj : s.reg 3 = word b j.val)
    (hk : s.reg 4 = word b k.val) :
    (execute (code ++ [.load 6 5]) s).reg 6 = s.mem (addr b a i j k) := by
  change (execute code s).mem ((execute code s).reg 5) = _
  rw [code_addr s a i j k hr ha hi hj hk]
  rfl

theorem code_store (s : State b) (a i j k : Fin m)
    (hr : s.reg 0 = word b m) (ha : s.reg 1 = word b a.val)
    (hi : s.reg 2 = word b i.val) (hj : s.reg 3 = word b j.val)
    (hk : s.reg 4 = word b k.val) :
    (execute (code ++ [.store 5 6]) s).mem = (s.write (addr b a i j k) (s.reg 6)).mem := by
  change ((execute code s).write ((execute code s).reg 5) (s.reg 6)).mem = _
  rw [code_addr s a i j k hr ha hi hj hk]
  rfl
end Address

end WMI.RAM

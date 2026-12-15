import WMI.Compiler
import WMI.GXCertificate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# End-to-end statement, independently of its implementation

The problem, read/write layout, machine semantics, and uniform time requirement
are explicit. This file states a proposition, not its general-case proof.
-/

namespace WMI.Contract

open WMI.RAM

/-- Signed-magnitude encoding pairs the magnitude with a sign bit. -/
def encodeInt (x : Int) : Nat :=
  2 * x.natAbs + if x < 0 then 1 else 0

theorem encodeInt_le (x : Int) : encodeInt x ≤ 2 * x.natAbs + 1 := by
  unfold encodeInt
  split <;> omega

structure Problem (F : Type) (r n : Nat) where
  left : Matrix (Fin r) (Fin n) F
  right : Matrix (Fin r) (Fin n) F
  weight : Fin n → Int

def Problem.admissible {F : Type} [Field F] {r n : Nat} (a : Problem F r n)
    (d : Nat) : Prop :=
  0 < r ∧ r ≤ n ∧
  (∀ j, (a.weight j).natAbs ≤ (n+2)^d) ∧
  (∃ p : Fin r → Fin n, (WMI.GX.cols a.left p).det ≠ 0) ∧
  (∃ p : Fin r → Fin n, (WMI.GX.cols a.right p).det ≠ 0)

def Problem.correct {F : Type} [Field F] {r n : Nat} (a : Problem F r n) :
    Option (Fin r → Fin n) → Prop :=
  WMI.GX.Correct a.left a.right a.weight

def matrixWords {F : Type} {q r n : Nat} (code : F → Fin q)
    (A : Matrix (Fin r) (Fin n) F) : List Nat :=
  (List.ofFn (fun i : Fin r => List.ofFn (fun j : Fin n => (code (A i j)).val))).flatten

/-- Header [r,n], signed weights, then two row-major matrices. -/
def inputWords {F : Type} {q r n : Nat} (code : F → Fin q) (a : Problem F r n) :
    List Nat :=
  [r,n] ++ List.ofFn (fun j : Fin n => encodeInt (a.weight j)) ++
    matrixWords code a.left ++ matrixWords code a.right

/-- Unused memory is initially zero; the 256 registers also start at zero. -/
def initial {b : Nat} (input : List Nat) : State b :=
  State.start (fun addr => word b (input[addr.val]?.getD 0))

/-- Tag 0 denotes infeasible; tag 1 denotes the basis at addresses 1,…,r.
All reported labels must be in the original ground set. -/
def output (b r n : Nat) (s : State b) (answer : Option (Fin r → Fin n)) : Prop :=
  match answer with
  | none => s.mem (word b 0) = word b 0
  | some p => s.mem (word b 0) = word b 1 ∧
      ∀ i, (s.mem (word b (i.val+1))).val = (p i).val

def legalInstruction (b : Nat) : Instr → Prop
  | .scalar (.lit _ v) => v < 2^b
  | .jz _ target | .jump target => target < 2^b
  | _ => True

def legalCode (b : Nat) (code : Program) : Prop :=
  code.length < 2^b ∧ ∀ op ∈ code, legalInstruction b op

def wordBits (c n : Nat) : Nat := c * (Nat.log2 (n+2)+1)

/-- One finite instruction stream per fixed field/encoding, weight-bound
degree and ε. No instruction-level oracle and no size-dependent advice. -/
def EpsilonUniform {F : Type} [Field F] {q : Nat} (encoding : F ≃ Fin q)
    (d : Nat) (ε : ℝ) : Prop :=
  ∃ (code : Program) (cword ctime : Nat), 0 < cword ∧ 0 < ctime ∧
    ∀ (r n : Nat) (a : Problem F r n), a.admissible d →
      let b := wordBits cword n
      let data := inputWords encoding a
      legalCode b code ∧ data.length ≤ 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
      ∃ (t : Nat) (s : State b) (answer : Option (Fin r → Fin n)),
        run code t (word b 0) (initial data) = some s ∧
        output b r n s answer ∧ a.correct answer ∧
        (t : ℝ) ≤ (ctime : ℝ) * n * (r : ℝ) ^ ((3 : ℝ) / 2 + ε)

end WMI.Contract

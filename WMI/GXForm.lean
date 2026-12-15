import WMI.GXRankABI
import WMI.PivotBankPivot

/-!
# A finite arithmetic macro for the rack headers

The expression trees describe a *fixed program*, parameterized only by
the field. Every leaf compiles to a move or literal, and every node to
an ordinary add or multiply. Arithmetic agrees modulo the physical
width without assuming that intermediate products are exact.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Rank

inductive Param where
  | labels | rank | width | rows | cols | bits | coord | key | left | right | weight
  deriving DecidableEq

def pin : Param → Reg
  | .labels => 140 | .rank => 102 | .width => 135 | .rows => 134
  | .cols => 133 | .bits => 136 | .coord => 227 | .key => 230
  | .left => 232 | .right => 233 | .weight => 234

inductive Expr where
  | lit (x : ℕ)
  | input (p : Param)
  | binary (add : Bool) (x y : Expr)
  deriving DecidableEq

def temp (i : ℕ) : Reg := ⟨200+i%26,by omega⟩

def Expr.emit (i : ℕ) : Expr → List Op
  | .lit v => [.lit (temp i) v]
  | .input p => [.mov (temp i) (pin p)]
  | .binary add x y => x.emit i ++ y.emit (i+1) ++
      [.alu (if add then .add else .mul) (temp i) (temp i) (temp (i+1))]

def Expr.depth : Expr → ℕ
  | .binary _ x y => max x.depth (y.depth+1)
  | _ => 1

def Expr.eval (ρ : Param → ℕ) : Expr → ℕ
  | .input p => ρ p
  | .lit v => v
  | .binary add x y => if add then x.eval ρ + y.eval ρ else x.eval ρ * y.eval ρ

def Given {b : ℕ} (s : State b) (ρ : Param → ℕ) := ∀ p, s.reg (pin p) = word b (ρ p)

def Safe (i : ℕ) (j : Reg) := j.val < 200+i ∨ 226 ≤ j.val

structure Result {b : ℕ} (s t : State b) (i v : ℕ) : Prop where
  value : t.reg (temp i) = word b v
  reg : ∀ j : Reg, Safe i j → t.reg j = s.reg j
  mem : t.mem = s.mem

variable {b i v : ℕ} {ρ : Param → ℕ} {s t : State b}

theorem pin_safe (p : Param) (i : ℕ) : Safe i (pin p) := by
  have : Safe 0 (pin p) := by cases p <;> unfold Safe <;> decide
  unfold Safe at *
  omega

theorem Result.keep (h : Result s t i v) (base : Given s ρ) : Given t ρ :=
  fun p => (h.reg _ (pin_safe p _)).trans (base _)

theorem newWord (hi : i < 26) (j : Reg) (hj : Safe i j) : j ≠ temp i := by
  rintro rfl
  unfold Safe temp at hj
  simp only [Nat.mod_eq_of_lt hi] at hj
  omega

theorem Expr.pos (x : Expr) : 0 < x.depth := by
  cases x <;> unfold depth <;> omega

theorem Expr.correct (x : Expr) (base : Given s ρ) (room : i+x.depth ≤ 26) :
    Result s (execute (x.emit i) s) i (x.eval ρ) := by
  have hi : i < 26 := by have := x.pos;omega
  induction x generalizing i s with
  | lit a =>
    exact ⟨State.put_eq _ _ _,fun j hj => State.put_ne _ _ (newWord hi j hj),rfl⟩
  | input p =>
    exact ⟨(State.put_eq _ _ _).trans (base p),fun j hj => State.put_ne _ _ (newWord hi j hj),rfl⟩
  | binary op x y ih ih' =>
    rw [depth] at room
    have left := ih base (by omega : i+x.depth ≤ 26) hi
    have right := ih' (left.keep base) (by omega : i+1+y.depth ≤ 26)
      (by have := y.pos;omega)
    have first := (right.reg (temp i) (by unfold Safe temp;simp only [Nat.mod_eq_of_lt hi];omega)).trans left.value
    rw [emit,execute_append,execute_append,execute_cons,execute_nil,Op.exec]
    refine ⟨?_,?_,right.mem.trans left.mem⟩
    · rw [State.put_eq,first,right.value,eval]
      cases op
      · exact timesWord _ _ _
      · exact addWord _ _ _
    · intro j hj
      rw [State.put_ne _ _ (newWord hi j hj),right.reg _ (by unfold Safe at *;omega),left.reg _ hj]

end WMI.GX.Net.Physical.Book.Link.Build.Form

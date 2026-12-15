import Std

/-!
# Fixed-width, finite-program Word-RAM

Only scalar instructions are primitive. Registers, addresses and memory cells
are machine words; the register file has 256 slots. Arithmetic is unsigned
modulo 2^b; subtraction wraps and shifts by at least the width give zero.
Code is separate from the one flat writable memory, which includes I/O.
-/
namespace WMI.RAM

abbrev Reg := Fin 256
abbrev Word (b : Nat) := Fin (2^b)

def word (b n : Nat) : Word b := ⟨n % 2^b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

variable {b : Nat}

@[simp] theorem word_val (n : Nat) : (word b n).val = n % 2^b := rfl

theorem word_exact {n : Nat} (h : n < 2^b) : (word b n).val = n := Nat.mod_eq_of_lt h

@[simp] theorem word_round (x : Word b) : word b x.val = x :=
  Fin.ext (word_exact x.isLt)

structure State (b : Nat) where
  reg : Reg → Word b
  mem : Word b → Word b

def State.start (m : Word b → Word b) : State b := ⟨fun _ => word b 0, m⟩
def State.put (s : State b) (d : Reg) (v : Word b) : State b :=
  {s with reg := fun i => if i = d then v else s.reg i}

def State.write (s : State b) (a v : Word b) : State b :=
  {s with mem := fun i => if i = a then v else s.mem i}

@[simp] theorem State.put_eq (s : State b) (d : Reg) (v : Word b) :
    (s.put d v).reg d = v := by simp [State.put]

@[simp] theorem State.put_ne (s : State b) {i d : Reg} (v : Word b) (h : i ≠ d) :
    (s.put d v).reg i = s.reg i := by simp [State.put, h]

@[simp] theorem State.put_mem (s : State b) (d : Reg) (v : Word b) :
    (s.put d v).mem = s.mem := rfl

@[simp] theorem State.write_eq (s : State b) (a v : Word b) :
    (s.write a v).mem a = v := by simp [State.write]

@[simp] theorem State.write_ne (s : State b) {i a : Word b} (v : Word b) (h : i ≠ a) :
    (s.write a v).mem i = s.mem i := by simp [State.write, h]

@[simp] theorem State.write_reg (s : State b) (a v : Word b) :
    (s.write a v).reg = s.reg := rfl

inductive Bin where
  | add | sub | mul | band | bor | bxor | shl | shr | lt | eq
  deriving Repr, DecidableEq

def Bin.eval (op : Bin) (x y : Word b) : Word b :=
  match op with
  | .add  => word b (x.val + y.val)
  | .sub  => word b (x.val + 2^b - y.val)
  | .mul  => word b (x.val * y.val)
  | .band => word b (x.val &&& y.val)
  | .bor  => word b (x.val ||| y.val)
  | .bxor => word b (x.val ^^^ y.val)
  | .shl  => if y.val < b then word b (x.val <<< y.val) else word b 0
  | .shr  => if y.val < b then word b (x.val >>> y.val) else word b 0
  | .lt   => word b (if x.val < y.val then 1 else 0)
  | .eq   => word b (if x.val = y.val then 1 else 0)

inductive Op where
  | lit (d : Reg) (v : Nat)
  | mov (d src : Reg)
  | alu (f : Bin) (d x y : Reg)
  | load (d a : Reg)
  | store (a v : Reg)
  deriving Repr, DecidableEq

def Op.exec (op : Op) (s : State b) : State b :=
  match op with
  | .lit d v => s.put d (word b v)
  | .mov d src => s.put d (s.reg src)
  | .alu f d x y => s.put d (f.eval (s.reg x) (s.reg y))
  | .load d a => s.put d (s.mem (s.reg a))
  | .store a v => s.write (s.reg a) (s.reg v)

inductive Cmd where
  | skip
  | op (o : Op)
  | seq (c d : Cmd)
  | branch (r : Reg) (yes no : Cmd)
  | loop (r : Reg) (body : Cmd)
  deriving Repr

/-- Control tests use "register nonzero". A taken then-arm and a loop
iteration also each pay for their unconditional jump. -/
inductive Exec : Cmd → State b → Nat → State b → Prop where
  | skip {s} : Exec .skip s 0 s
  | op {s} {o : Op} : Exec (.op o) s 1 (o.exec s)
  | seq {c d s t u k l} : Exec c s k t → Exec d t l u → Exec (.seq c d) s (k + l) u
  | yes {r c d s t k} : (s : State b).reg r ≠ word b 0 → Exec c s k t →
      Exec (.branch r c d) s (1 + k + 1) t
  | no {r c d s t k} : (s : State b).reg r = word b 0 → Exec d s k t →
      Exec (.branch r c d) s (1 + k) t
  | stop {r c s} : (s : State b).reg r = word b 0 → Exec (.loop r c) s 1 s
  | more {r c s t u k l} : (s : State b).reg r ≠ word b 0 → Exec c s k t →
      Exec (.loop r c) t l u → Exec (.loop r c) s (1 + k + 1 + l) u

def block : List Op → Cmd
  | [] => .skip
  | x :: xs => .seq (.op x) (block xs)

def execute (xs : List Op) (s : State b) : State b :=
  xs.foldl (fun t op => op.exec t) s

@[simp] theorem execute_nil (s : State b) : execute [] s = s := rfl
@[simp] theorem execute_cons (x : Op) (xs : List Op) (s : State b) :
    execute (x :: xs) s = execute xs (x.exec s) := rfl
@[simp] theorem execute_append (xs ys : List Op) (s : State b) :
    execute (xs ++ ys) s = execute ys (execute xs s) := List.foldl_append

theorem block_exec (xs : List Op) (s : State b) :
    Exec (block xs) s xs.length (execute xs s) := by
  induction xs generalizing s with
  | nil => exact .skip
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_comm]
    exact .seq .op (ih (x.exec s))

end WMI.RAM

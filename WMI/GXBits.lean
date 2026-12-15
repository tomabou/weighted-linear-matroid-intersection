import WMI.Machine

/-!
# Bit-sliced distance arithmetic on the flat ISA

Registers 110,111,112 are plane pointers, 113 is the remaining
plane count and 114 is a carry, borrow or selector mask. The
operations process an entire word of independent lanes. Plane zero
is least significant. No table or SIMD operation is primitive.
-/
namespace WMI.GX.Bits
open WMI.RAM

inductive Gate where
  | plus
  | minus
  | select
  deriving DecidableEq

variable {b : Nat}

def bit (v : Word b) (i : Fin b) : Bool := v.val.testBit i.val

def mix (g : Gate) (x y c : Word b) : Word b × Word b :=
  let t := Bin.eval .bxor x y
  let h := Bin.eval .band t c
  match g with
  | .plus => (Bin.eval .bxor t c,Bin.eval .bor (Bin.eval .band x y) h)
  | .minus => (Bin.eval .bxor t c,Bin.eval .bor (Bin.eval .band t y) (Bin.eval .bxor c h))
  | .select => (Bin.eval .bxor y h,c)

def cell (g : Gate) (x y c : Bool) : Bool × Bool :=
  let t := x ^^ y
  let h := t && c
  match g with
  | .plus => (t ^^ c,(x && y) || h)
  | .minus => (t ^^ c,(t && y) || (c ^^ h))
  | .select => (y ^^ h,c)

theorem mix_cell (g : Gate) (x y c : Word b) (i : Fin b) :
    (bit (mix g x y c).1 i,bit (mix g x y c).2 i) =
      cell g (bit x i) (bit y i) (bit c i) := by
  cases g <;> simp [mix,cell,bit,Bin.eval,Nat.testBit_mod_two_pow,i.isLt,
    Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]

def Spec (g : Gate) (w x y : Nat) (c : Bool) (z : Nat) (d : Bool) : Prop :=
  match g with
  | .plus => x + y + c.toNat = z + 2^w * d.toNat
  | .minus => x + 2^w * d.toNat = y + c.toNat + z
  | .select => z = (if c then x else y) ∧ c = d

theorem local_spec (g : Gate) (x y c : Bool) :
    Spec g 1 x.toNat y.toNat c (cell g x y c).1.toNat (cell g x y c).2 := by
  cases g <;> cases x <;> cases y <;> cases c <;> simp [Spec,cell]

theorem join {g : Gate} {c d e : Bool} {x y l w u v z : Nat}
    (one : Spec g 1 x y c l d) (more : Spec g w u v d z e) :
    Spec g (w+1) (x+2*u) (y+2*v) c (l+2*z) e := by
  cases g
  · simp only [Spec,Nat.pow_succ] at *
    rw [Nat.mul_right_comm _ 2]
    omega
  · simp only [Spec,Nat.pow_succ] at *
    rw [Nat.mul_right_comm _ 2]
    omega
  · simp only [Spec] at *
    obtain ⟨rfl,rfl⟩ := one
    obtain ⟨rfl,rfl⟩ := more
    cases c <;> simp

def logic : Gate → List Op
  | .plus =>
    [.alu .bxor 119 118 114,.alu .band 120 116 117,
     .alu .band 121 118 114,.alu .bor 114 120 121,.store 112 119]
  | .minus =>
    [.alu .bxor 119 118 114,.alu .band 120 118 117,.alu .band 121 118 114,
     .alu .bxor 121 114 121,.alu .bor 114 120 121,.store 112 119]
  | .select =>
    [.alu .band 121 118 114,.alu .bxor 119 117 121,.store 112 119]

def step (g : Gate) : List Op :=
  [.load 116 110,.load 117 111,.alu .bxor 118 116 117] ++ logic g ++
    [.lit 115 1,.alu .add 110 110 115,.alu .add 111 111 115,.alu .add 112 112 115,.alu .sub 113 113 115]

def code (g : Gate) := Cmd.loop 113 (block (step g))
def clocks (g : Gate) (w : Nat) := ((step g).length+2)*w+1

theorem cost (g : Gate) (w : Nat) : clocks g w ≤ 16*w+1 := by
  unfold clocks
  have h : (step g).length+2 ≤ 16 := by cases g <;> decide
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

def read (g : Gate) (s : State b) :=
  mix g (s.mem (s.reg 110)) (s.mem (s.reg 111)) (s.reg 114)

theorem step_data (g : Gate) (s : State b) :
    let t := execute (step g) s
    t.reg 114 = (read g s).2 ∧
    ∀ a, t.mem a = if a = s.reg 112 then (read g s).1 else s.mem a := by
  cases g <;> exact ⟨rfl,fun _ => rfl⟩

theorem step_ptr (g : Gate) (s : State b) :
    let t := execute (step g) s
    t.reg 110 = Bin.eval .add (s.reg 110) (word b 1) ∧
    t.reg 111 = Bin.eval .add (s.reg 111) (word b 1) ∧
    t.reg 112 = Bin.eval .add (s.reg 112) (word b 1) ∧
    t.reg 113 = Bin.eval .sub (s.reg 113) (word b 1) := by
  cases g <;> exact ⟨rfl,rfl,rfl,rfl⟩

def privateOp : Op → Bool
  | .store _ _ => true
  | .lit d _ | .alu _ d _ _ | .mov d _ | .load d _ => decide (110 ≤ d.val ∧ d.val ≤ 121)

theorem step_frame (g : Gate) (s : State b) (i : Reg) (hi : i.val < 110 ∨ 121 < i.val) :
    (execute (step g) s).reg i = s.reg i := by
  have he : (step g).all privateOp = true := by cases g <;> decide
  generalize step g = xs at he ⊢
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at he
    rw [execute_cons,ih _ he.2]
    have hx := he.1
    cases x with
    | store => rfl
    | lit d | mov d | alu _ d | load d =>
      have hd : 110 ≤ d.val ∧ d.val ≤ 121 := of_decide_eq_true hx
      exact State.put_ne s _ (by rintro rfl;omega)

structure Ready (s : State b) (p q z w : Nat) : Prop where
  x : (s.reg 110).val = p
  y : (s.reg 111).val = q
  out : (s.reg 112).val = z
  count : (s.reg 113).val = w
  px : p + w < 2^b
  py : q + w < 2^b
  pz : z + w < 2^b
  safeX : p = z ∨ p+w ≤ z ∨ z+w ≤ p
  safeY : q = z ∨ q+w ≤ z ∨ z+w ≤ q

variable {p q z w : Nat} {s t : State b}

theorem Ready.next (h : Ready s p q z (w+1)) (g : Gate) :
    Ready (execute (step g) s) (p+1) (q+1) (z+1) w := by
  obtain ⟨hx,hy,hz,hn,hp,hq,ho,ha,hb⟩ := h
  obtain ⟨u,v,j,k⟩ := step_ptr g s
  have hw : 1 < 2^b := by omega
  refine ⟨?_,?_,?_,?_,by omega,by omega,by omega,by omega,by omega⟩
  · rw [u,Bin.eval,hx,word_exact hw,word_exact (by omega)]
  · rw [v,Bin.eval,hy,word_exact hw,word_exact (by omega)]
  · rw [j,Bin.eval,hz,word_exact hw,word_exact (by omega)]
  · rw [k,Bin.eval,hn,word_exact hw,show w+1+2^b-1 = w+2^b by omega,
        word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def Lane (s : State b) (p w : Nat) (i : Fin b) (x : Nat) : Prop :=
  x < 2^w ∧ ∀ j < w, bit (s.mem (word b (p+j))) i = x.testBit j

def Effect (g : Gate) (s t : State b) (p q z w : Nat) : Prop :=
  ∀ (i : Fin b) x y, Lane s p w i x → Lane s q w i y →
    ∃ v, Lane t z w i v ∧ Spec g w x y (bit (s.reg 114) i) v (bit (t.reg 114) i)

structure Frame (s t : State b) (z w : Nat) : Prop where
  reg : ∀ i : Reg, i.val < 110 ∨ 121 < i.val → t.reg i = s.reg i
  mem : ∀ a : Word b, a.val < z ∨ z+w ≤ a.val → t.mem a = s.mem a

end WMI.GX.Bits

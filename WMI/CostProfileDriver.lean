import WMI.PackedWalk
import WMI.PackedRows

/-! A native fixed-code depth-first driver for ordered profile recursion.
Only the phase word is spilled; the parent heap position and height are
recovered from its child. Left-view, residual and merge instructions
remain parameters of the fixed program, not advice depending on data. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed.Walk
variable {b i h p d m : ℕ} {s t : State b}

structure Calls where
  leaf : Cmd
  left : Cmd
  residual : Cmd
  merge : Cmd

def mark : List Op := [.lit 225 1]
def push : List Op :=
  [.store 222 225,.alu .add 222 222 226,.alu .add 223 223 226,
   .alu .shl 220 220 226,.alu .sub 221 221 226]
def inspect : List Op := [.alu .sub 227 222 226,.load 228 227]
def up : List Op := [.alu .shr 220 220 226,.alu .add 221 221 226]
def turn : List Op := [.store 227 226] ++ up
def right : List Op :=
  [.alu .shl 220 220 226,.alu .add 220 220 226,.alu .sub 221 221 226,.lit 225 0]
def pop : List Op := up ++ [.mov 222 227,.alu .sub 223 223 226]
def halt : Cmd := .op (.lit 224 0)
def enter (C : Calls) : Cmd :=
  .branch 221 (.seq C.left (block push)) (.seq C.leaf (block mark))
def resume (C : Calls) : Cmd :=
  .seq (block inspect)
    (.branch 228 (.seq (block pop) C.merge) (.seq (block turn) (.seq C.residual (block right))))
def body (C : Calls) : Cmd := .branch 225 (.branch 223 (resume C) halt) (enter C)
def code (C : Calls) : Cmd := .loop 224 (body C)

structure Cursor (s : State b) (i h p d m : ℕ) : Prop where
  node : s.reg 220 = word b i
  rank : s.reg 221 = word b h
  top : s.reg 222 = word b p
  depth : s.reg 223 = word b d
  run : s.reg 224 = word b 1
  mode : s.reg 225 = word b m
  one : s.reg 226 = word b 1

structure Room (b i h p d : ℕ) : Prop where
  tree : (i+1)*2^h ≤ 2^b
  height : h < 2^b
  stack : p+h < 2^b
  depth : d+h < 2^b
  word : 1<b

structure Keep (W : Word b → Prop) (p : ℕ) (s t : State b) : Prop where
  regs : ∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=s.reg z
  lower : ∀ z : Word b, z.val<p → t.mem z=s.mem z
  watch : ∀ z : Word b, W z → t.mem z=s.mem z

theorem Cursor.keep {W : Word b → Prop} (A : Cursor s i h p d m) (K : Keep W p s t) :
    Cursor t i h p d m := by
  constructor <;> first
  | exact (K.regs _ (by decide) (by decide)).trans A.node
  | exact (K.regs _ (by decide) (by decide)).trans A.rank
  | exact (K.regs _ (by decide) (by decide)).trans A.top
  | exact (K.regs _ (by decide) (by decide)).trans A.depth
  | exact (K.regs _ (by decide) (by decide)).trans A.run
  | exact (K.regs _ (by decide) (by decide)).trans A.mode
  | exact (K.regs _ (by decide) (by decide)).trans A.one

theorem Room.node_lt (R : Room b i h p d) : i<2^b := by
  have hb : 0<2^h := Nat.pow_pos (by decide)
  exact (Nat.lt_succ_self _).trans_le ((Nat.le_mul_of_pos_right _ hb).trans R.tree)

theorem Room.left (R : Room b i (h+1) p d) : Room b (2*i) h (p+1) (d+1) := by
  have ha := R.height
  have hp := R.stack
  have hd := R.depth
  refine ⟨?_,by omega,by omega,by omega,R.word⟩
  calc
    _ ≤ ((i+1)*2)*2^h := Nat.mul_le_mul_right _ (by omega)
    _ = (i+1)*2^(h+1) := by rw [Nat.pow_succ];ac_rfl
    _ ≤ _ := R.tree

theorem Room.right (R : Room b i (h+1) p d) : Room b (2*i+1) h (p+1) (d+1) := by
  have ha := R.height
  have hp := R.stack
  have hd := R.depth
  refine ⟨?_,by omega,by omega,by omega,R.word⟩
  calc
    _ = ((i+1)*2)*2^h := by congr 1;omega
    _ = (i+1)*2^(h+1) := by rw [Nat.pow_succ];ac_rfl
    _ ≤ _ := R.tree

private theorem incSl {j : ℕ} (b₁ : 1<b) (hj : j<2^b) :
    Bin.eval .shl (word b j) (word b 1) = word b (2*j) := by
  have hz : 1<2^b := Nat.one_lt_two_pow (by omega)
  rw [Bin.eval,word_exact hj,word_exact hz,ite_eq_left b₁,Nat.shiftLeft_eq]
  simp [Nat.mul_comm]

private theorem upNode {i m : ℕ} (b₁ : 1<b) (hf : 2*i+m<2^b) (hm : m<2) :
    Bin.eval .shr (word b (2*i+m)) (word b 1) = word b i := by
  have hz : 1<2^b := Nat.one_lt_two_pow (by omega)
  rw [Bin.eval,word_exact hf,word_exact hz,ite_eq_left b₁,Nat.shiftRight_eq_div_pow]
  congr 1
  omega

theorem mark_cursor (A : Cursor s i 0 p d 0) : Cursor (execute mark s) i 0 p d 1 :=
  ⟨A.node,A.rank,A.top,A.depth,A.run,rfl,A.one⟩

theorem push_cursor (A : Cursor s i (h+1) p d 0) (R : Room b i (h+1) p d) :
    Cursor (execute push s) (2*i) h (p+1) (d+1) 0 := by
  refine ⟨?_,?_,?_,?_,A.run,A.mode,A.one⟩
  · change Bin.eval .shl (s.reg 220) (s.reg 226) = _
    rw [A.node,A.one,incSl R.word R.node_lt]
  · change Bin.eval .sub (s.reg 221) (s.reg 226) = _
    rw [A.rank,A.one,wSub R.height (by omega)]
    rfl
  · change Bin.eval .add (s.reg 222) (s.reg 226) = _
    rw [A.top,A.one,wAdd]
  · change Bin.eval .add (s.reg 223) (s.reg 226) = _
    rw [A.depth,A.one,wAdd]

theorem push_mem (A : Cursor s i (h+1) p d 0) :
    (execute push s).mem = (s.write (word b p) (word b 0)).mem := by
  change (s.write (s.reg 222) (s.reg 225)).mem = _
  rw [A.top,A.mode]

theorem inspected {j : ℕ} (A : Cursor s j h (p+1) (d+1) 1) (hp : p+1<2^b) :
    let u := execute inspect s
    Cursor u j h (p+1) (d+1) 1 ∧
      u.reg 227 = word b p ∧ u.reg 228 = s.mem (word b p) ∧ u.mem=s.mem := by
  let u := execute inspect s
  have H : u.reg 227 = word b p := by
    change Bin.eval .sub (s.reg 222) (s.reg 226) = _
    rw [A.top,A.one,wSub hp (by omega)]
    rfl
  exact ⟨⟨A.node,A.rank,A.top,A.depth,A.run,A.mode,A.one⟩,H,
    by change s.mem (u.reg 227) = _;rw [H],rfl⟩

theorem turn_cursor (A : Cursor s (2*i) h (p+1) (d+1) 1) (R : Room b i (h+1) p d) :
    Cursor (execute turn s) i (h+1) (p+1) (d+1) 1 := by
  refine ⟨?_,?_,A.top,A.depth,A.run,A.mode,A.one⟩
  · change Bin.eval .shr (s.reg 220) (s.reg 226) = _
    rw [A.node,A.one,←Nat.add_zero (2*i),upNode R.word (by have := R.left.node_lt;omega) (by decide)]
  · change Bin.eval .add (s.reg 221) (s.reg 226) = _
    rw [A.rank,A.one,wAdd]

theorem turn_mem (A : Cursor s (2*i) h (p+1) (d+1) 1) (H : s.reg 227 = word b p) :
    (execute turn s).mem = (s.write (word b p) (word b 1)).mem := by
  change (s.write (s.reg 227) (s.reg 226)).mem = _
  rw [H,A.one]

theorem right_cursor (A : Cursor s i (h+1) (p+1) (d+1) 1) (R : Room b i (h+1) p d) :
    Cursor (execute right s) (2*i+1) h (p+1) (d+1) 0 := by
  refine ⟨?_,?_,A.top,A.depth,A.run,rfl,A.one⟩
  · change Bin.eval .add (Bin.eval .shl (s.reg 220) (s.reg 226)) (s.reg 226) = _
    rw [A.node,A.one,incSl R.word R.node_lt,wAdd]
  · change Bin.eval .sub (s.reg 221) (s.reg 226) = _
    rw [A.rank,A.one,wSub R.height (by omega)];rfl

theorem pop_cursor (A : Cursor s (2*i+1) h (p+1) (d+1) 1) (R : Room b i (h+1) p d)
    (H : s.reg 227 = word b p) : Cursor (execute pop s) i (h+1) p d 1 := by
  refine ⟨?_,?_,H,?_,A.run,A.mode,A.one⟩
  · change Bin.eval .shr (s.reg 220) (s.reg 226) = _
    rw [A.node,A.one,upNode R.word R.right.node_lt (by decide)]
  · change Bin.eval .add (s.reg 221) (s.reg 226) = _
    rw [A.rank,A.one,wAdd]
  · change Bin.eval .sub (s.reg 223) (s.reg 226) = _
    have hf := R.depth
    rw [A.depth,A.one,wSub (by omega) (by omega)];rfl

end WMI.Cost.ProfileDriver


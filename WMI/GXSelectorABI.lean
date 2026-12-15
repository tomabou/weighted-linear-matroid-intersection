import WMI.GXBookSelect

/-!
# Fixed register header for the four selector calls

125..128 are the four distance starts, 129..132 the four bitmaps,
133..134 the free/basic packet counts, 135 the width in planes,
136 the word width, 137 the shared threshold broadcast address. The
four returned stream ends are in 95..98; register 138 accumulates
the branch flag. Register 141 and all higher controls are untouched.
-/
namespace WMI.GX.Net.Physical.Book.Select
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Packed.Rows WMI.Search.Lanes Lane Lane.Stream

def ptr : Bank → Reg
  | (false,false) => 125
  | (false,true) => 126
  | (true,false) => 127
  | (true,true) => 128
def bitmap : Bank → Reg
  | (false,false) => 129
  | (false,true) => 130
  | (true,false) => 131
  | (true,true) => 132
def endReg : Bank → Reg
  | (false,false) => 95
  | (false,true) => 96
  | (true,false) => 97
  | (true,true) => 98

def packetsReg (a : Bank) : Reg := if a.2 then 133 else 134

theorem end_bounds (a : Bank) : 95 ≤ (endReg a).val ∧ (endReg a).val ≤ 98 := by
  rcases a with ⟨i,j⟩;cases i <;> cases j <;> decide

theorem end_ne {a c : Bank} (h : a ≠ c) : endReg a ≠ endReg c := by
  rcases a with ⟨i,j⟩
  rcases c with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> first | decide | contradiction

def prepare (a : Bank) : List Op := [
  .mov 100 (ptr a),.mov 101 137,.mov 102 (bitmap a),.mov 103 136,
  .mov 106 135,.mov 109 (packetsReg a),.alu .add 2 109 109,
  .alu .add 2 102 2,.lit 107 1,.alu .add 2 2 107]

def finish (a : Bank) : List Op := [.mov (endReg a) 2,.alu .bor 138 138 107]
def visit (a : Bank) := Cmd.seq (block (prepare a)) (.seq Front.Emit.listCode (block (finish a)))

variable {E K : Type} {r b : ℕ} {g : Book E K r b} {s t : State b}

structure Header (g : Book E K r b) (s : State b) : Prop where
  big : 1 < b
  stride : (s.reg 1).val = 2^((b-1).log2)
  data : ∀ a, (s.reg (ptr a)).val = g.space.dist a
  start : ∀ a, (s.reg (bitmap a)).val = g.work a
  count : ∀ a, (s.reg (packetsReg a)).val = g.count a
  width : (s.reg 135).val = planes r
  bits : (s.reg 136).val = b
  time : (s.reg 137).val = g.time

def Stable (s t : State b) : Prop :=
  t.reg 1 = s.reg 1 ∧ ∀ z : Reg, 17 < z.val →
    z.val < 95 ∨ z.val = 99 ∨ 121 < z.val ∧ z.val ≠ 138 → t.reg z = s.reg z

theorem Header.startCall (h : Header g s) (a : Bank) (f : g.Fit) :
    Front.Emit.Ports (execute (prepare a) s) (g.space.dist a) g.time (g.work a)
      (planes r) (g.count a) (g.output a) := by
  have hh := g.work_fit a f
  have hh' := g.ends a
  have start := g.work_lower a
  have dist := g.distances a
  have limit : g.work a+1+2*g.count a < 2^b := by unfold output at hh';omega
  have cursor : ((execute (prepare a) s).reg 2).val = g.output a := by
    have he : (execute (prepare a) s).reg 2 =
        Bin.eval .add (Bin.eval .add (s.reg (bitmap a))
          (Bin.eval .add (s.reg (packetsReg a)) (s.reg (packetsReg a)))) (word b 1) := by
      rcases a with ⟨i,j⟩;cases i <;> cases j <;> rfl
    rw [he,Bin.eval,Bin.eval,Bin.eval,h.start,h.count,
      word_exact (by omega : g.count a+g.count a < 2^b),
      word_exact (by omega : g.work a+(g.count a+g.count a)<2^b),
      word_exact (by omega : 1 < 2^b),word_exact (by omega)]
    unfold output
    omega
  refine ⟨⟨?_,?_,?_,?_,?_,by omega,by omega,start⟩,h.big,?_,cursor,?_,le_rfl,g.count_fit a f⟩
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.data _
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.time
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.start _
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.width
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.count _
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.stride
  · rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact h.bits

theorem Stable.header (h : Stable s t) (h₀ : Header g s) : Header g t := by
  refine ⟨h₀.big,by rw [h.1,h₀.stride],?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> rw [h.2 _ (by decide) (by decide),h₀.data]
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> rw [h.2 _ (by decide) (by decide),h₀.start]
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> rw [h.2 _ (by decide) (by decide),h₀.count]
  · rw [h.2 _ (by decide) (by decide),h₀.width]
  · rw [h.2 _ (by decide) (by decide),h₀.bits]
  · rw [h.2 _ (by decide) (by decide),h₀.time]

theorem prep_save (a : Bank) (z : Reg) (hz : 17 < z.val) (hr : z.val < 100 ∨ 121 < z.val) :
    (execute (prepare a) s).reg z = s.reg z := by
  have ne (u : Reg) (hu : 100 ≤ u.val ∧ u.val ≤ 121) : z ≠ u := by rintro rfl;omega
  have h2 : z ≠ 2 := by rintro rfl;revert hz;decide
  apply saved (block_exec _ _)
  simp [saves,silent,prepare,block,h2,ne 100 (by decide),ne 101 (by decide),
    ne 102 (by decide),ne 103 (by decide),ne 106 (by decide),ne 107 (by decide),ne 109 (by decide)]

theorem post (a : Bank) (s : State b) : (execute (finish a) s).reg (endReg a) = s.reg 2 ∧
    (execute (finish a) s).reg 138 = Bin.eval .bor (s.reg 138) (s.reg 107) := by
  rcases a with ⟨i,j⟩;cases i <;> cases j <;> exact ⟨rfl,rfl⟩

theorem bor (x y : Word b) : Bin.eval .bor x y ≠ word b 0 ↔ x ≠ word b 0 ∨ y ≠ word b 0 := by
  simp only [Front.detect,bit,Bin.eval,word_val,Nat.testBit_mod_two_pow,Nat.testBit_or,
    decide_eq_true (Fin.isLt _),Bool.true_and,Bool.or_eq_true,exists_or]

end WMI.GX.Net.Physical.Book.Select

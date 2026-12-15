import WMI.GXPrepare

/-!
# Returning one distance to the signed key tape

The packet index is read a second time after the threshold loop.
Only field 2 of each four-word signed key record is written. The
right-singleton bit gates a branchless minimum in register 224.
Register 225 contains the saved packet width, 226 the priority top,
227 the read-only index, and 230..231 the tape pointer and length.
-/
namespace WMI.GX.Net.Physical.Book.Link.Emit
open WMI.RAM WMI.GX.Bits WMI.GX.Dist Lane Lane.Stream

variable {E K : Type} {r b p a n d j : ℕ} {g : Book E K r b} {s t : State b}
variable {v : V E r}

def setup : List Op := [.mov 63 227,.mov 64 231,.mov 65 230,.lit 66 1,.lit 67 3,.lit 68 4,
  .lit 69 2,.lit 70 5,.alu .mul 224 70 102,.alu .add 224 224 66,.mov 223 226]
def gather : List Op := [.load 110 63,.alu .add 71 63 66,.load 111 71,.mov 113 225]
def send : List Op := [
  .alu .add 71 63 67,.load 72 71,.alu .lt 73 114 224,.alu .mul 73 73 72,
  .alu .sub 74 114 224,.alu .mul 74 74 73,.alu .add 224 224 74,
  .alu .add 71 65 69,.store 71 114,.alu .add 63 63 68,.alu .add 65 65 68,.alu .sub 64 64 66]
def body := Cmd.seq (block gather) (.seq Index.fetch (block send))
def loop := Cmd.loop 64 body
def code := Cmd.seq (block setup) loop

structure Ready (s : State b) (r p a n d : ℕ) : Prop where
  input : (s.reg 63).val = p
  count : (s.reg 64).val = n
  dest : (s.reg 65).val = a
  one : (s.reg 66).val = 1
  three : (s.reg 67).val = 3
  four : (s.reg 68).val = 4
  two : (s.reg 69).val = 2
  width : (s.reg 225).val = planes r
  best : (s.reg 224).val = d
  big : 1 < b
  low : p + 4*n < 2^b
  room : a + 4*n < 2^b

theorem openReady (rank : s.reg 102 = word b r) (cap : 29*r+5 < 2^b) (hb : 1 < b)
    (width : (s.reg 225).val = planes r) (coords : s.reg 227 = word b p)
    (keys : s.reg 230 = word b a) (len : s.reg 231 = word b n)
    (lo : p+4*n < 2^b) (fit : a+4*n < 2^b) :
    Ready (execute setup s) r p a n (5*r+1) := by
  refine ⟨?_,?_,?_,word_exact (by omega),word_exact (by omega),word_exact (by omega),
    word_exact (by omega),width,?_,hb,lo,fit⟩
  · change (s.reg 227).val = p
    rw [coords,word_exact (by omega)]
  · change (s.reg 231).val = n
    rw [len,word_exact (by omega)]
  · change (s.reg 230).val = a
    rw [keys,word_exact (by omega)]
  · change (Bin.eval .add (Bin.eval .mul (word b 5) (s.reg 102)) (word b 1)).val = _
    rw [Bin.eval,Bin.eval,rank,word_exact (by omega : r < 2^b),word_exact (by omega : 5 < 2^b),
      word_exact (by omega : 5*r < 2^b),word_exact (by omega : 1 < 2^b),word_exact (by omega)]

theorem Ready.keep (h : Ready s r p a n d)
    (fr : ∀ j : Reg, j.val < 110 ∨ 121 < j.val → t.reg j = s.reg j) :
    Ready t r p a n d := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,h.big,h.low,h.room⟩ <;> rw [fr _ (by decide)]
  · exact h.input
  · exact h.count
  · exact h.dest
  · exact h.one
  · exact h.three
  · exact h.four
  · exact h.two
  · exact h.width
  · exact h.best

theorem gather_frame (s : State b) (j : Reg)
    (hj : j.val < 71 ∨ 71 < j.val ∧ j.val < 110 ∨ 121 < j.val) :
    (execute gather s).reg j = s.reg j := by
  have nt (i : Reg) (hi : i.val=71 ∨ 110 ≤ i.val ∧ i.val ≤ 121) : j ≠ i := by rintro rfl;omega
  apply WMI.Packed.Rows.saved (block_exec _ _)
  simp [WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,block,gather,nt 71 (by decide),
    nt 110 (by decide),nt 111 (by decide),nt 113 (by decide)]

theorem Ready.gathered (h : Ready s r p a n d) : Ready (execute gather s) r p a n d :=
  ⟨h.input,h.count,h.dest,h.one,h.three,h.four,h.two,h.width,h.best,h.big,h.low,h.room⟩

def decideMin (old x flag : Word b) :=
  Bin.eval .add old (Bin.eval .mul (Bin.eval .sub x old)
    (Bin.eval .mul (Bin.eval .lt x old) flag))

theorem min_value {P : Prop} [Decidable P] (fit : j < 2^b) (lo : d < 2^b) (big : 1 < 2^b) :
    (decideMin (word b d) (word b j) (word b (if P then 1 else 0))).val =
      if P then min d j else d := by
  by_cases h : P
  · rw [ite_eq_left h,ite_eq_left h,decideMin,show Bin.eval .mul
        (Bin.eval .lt (word b j) (word b d)) (word b 1) =
        Bin.eval .lt (word b j) (word b d) by rw [Bin.eval,word_exact big,Nat.mul_one,word_round]]
    change (Bits.Mate.choose (word b j) (word b d)).val = _
    rw [Bits.Mate.choose_min fit lo,word_exact (by omega)]
  · rw [ite_eq_right h,ite_eq_right h]
    simp [decideMin,Bin.eval,Nat.mod_eq_of_lt lo]

variable [Field K] [DecidableEq E] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {q : c.At}

def update (q : c.At) (v : V E r) (d j : ℕ) := if Ends q v then min d j else d

theorem Ready.locate (h : Ready s r p a n d) (l : Slot g q s p v) :
    Index.At (execute gather s) (g.directory.addr v) (planes r) (g.directory.lane v) := by
  refine ⟨?_,?_,h.width,g.directory.fits _,h.big⟩
  · change (s.mem (s.reg 63)).val = _
    rw [show s.reg 63 = word b p by rw [←h.input,word_round],l.address]
  · change (s.mem (Bin.eval .add (s.reg 63) (s.reg 66))).val = _
    rw [Bin.eval,h.input,h.one,l.index]

theorem Ready.next (h : Ready s r p a (n+1) d) (l : Slot g q s p v)
    (val : s.reg 114 = word b j) (limit : j < 2^b) :
    Ready (execute send s) r (p+4) (a+4) n (update q v d j) := by
  have hs := h.low
  have ht := h.room
  refine ⟨?_,?_,?_,h.one,h.three,h.four,h.two,h.width,?_,h.big,by omega,by omega⟩
  · change (Bin.eval .add (s.reg 63) (s.reg 68)).val = _
    rw [Bin.eval,h.input,h.four,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 64) (s.reg 66)).val = _
    rw [Bin.eval,h.count,h.one,word_val,show n+1+2^b-1=n+2^b by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · change (Bin.eval .add (s.reg 65) (s.reg 68)).val = _
    rw [Bin.eval,h.dest,h.four,word_exact (by omega)]
  · have hd : d < 2^b := h.best ▸ (s.reg 224).isLt
    change (decideMin (s.reg 224) (s.reg 114) (s.mem (Bin.eval .add (s.reg 63) (s.reg 67)))).val = _
    rw [show s.reg 224 = word b d by rw [←h.best,word_round],val,Bin.eval,h.input,h.three,l.endBit]
    exact min_value limit hd (by omega)

omit [Field K] [DecidableEq E] in
theorem Ready.store (h : Ready s r p a n d) (val : s.reg 114 = word b j) :
    (execute send s).mem = (s.write (word b (a+2)) (word b j)).mem := by
  change (s.write (Bin.eval .add (s.reg 65) (s.reg 69)) (s.reg 114)).mem = _
  rw [Bin.eval,h.dest,h.two,val]

end WMI.GX.Net.Physical.Book.Link.Emit

import WMI.PackedSliceBits
import WMI.StepPriorityRows

/-! # Two adjacent writes for an unaligned short packet -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Compact
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

/-- Preserve the prefix strictly below the current lane. High source
bits are allowed to be arbitrary, even in a partial final packet. -/
def join (old fresh : Word b) (k : ℕ) :=
  Bin.eval .bor (Bin.eval .band old (Slice.low b k)) (Bin.eval .shl fresh (word b k))

def spill (fresh : Word b) (k : ℕ) :=
  Bin.eval .shr fresh (word b (b-k))

theorem read_join (old fresh : Word b) (hk : k<b) (hi : i<b) :
    (join old fresh k).val.testBit i =
      if i<k then old.val.testBit i else fresh.val.testBit (i-k) := by
  unfold join Slice.low
  rw [show Bin.eval .shl fresh (word b k)=word b (fresh.val <<< k) by
    rw [Bin.eval,word_exact (hk.trans Nat.lt_two_pow_self),ite_eq_left hk]]
  simp only [Bin.eval,word_val,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.true_and]
  by_cases low : i<k
  · simp [low, Nat.not_le_of_lt low]
  · simp [low,Nat.le_of_not_gt low]

theorem read_spill (fresh : Word b) (hk : 0<k) (hi : i<b) :
    (spill fresh k).val.testBit i = fresh.val.testBit (b-k+i) := by
  have lt : b-k<b := by omega
  rw [spill,Bin.eval,word_exact (lt.trans Nat.lt_two_pow_self),ite_eq_left lt]
  simp only [word_val,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,Nat.testBit_shiftRight]

def atom : List Op :=
  [.load 24 20,.load 25 21,.alu .band 25 25 18,.alu .shl 26 24 17,.alu .bor 25 25 26,
   .store 21 25,.alu .shr 24 24 19,.store 22 24,
   .alu .add 20 20 15,.alu .add 21 21 15,.alu .add 22 22 15,.alu .sub 23 23 15]
def packets : Cmd := .loop 23 (block atom)

structure Plane (s : State b) (x d a j k : ℕ) : Prop where
  src : s.reg 20=word b x
  dst : s.reg 21=word b d
  tail : s.reg 22=word b a
  len : s.reg 23=word b j
  mask : s.reg 18=Slice.low b k
  remain : s.reg 19=word b (b-k)
  pos : s.reg 17=word b k
  one : s.reg 15=word b 1

theorem Plane.next (A : Plane s x d a (j+1) k) (fit : j+1 < 2^b) :
    Plane (execute atom s) (x+1) (d+1) (a+1) j k := by
  refine ⟨?_,?_,?_,?_,A.mask,A.remain,A.pos,A.one⟩
  · change Bin.eval .add (s.reg 20) (s.reg 15)=_
    rw [A.src,A.one,wAdd]
  · change Bin.eval .add (s.reg 21) (s.reg 15)=_
    rw [A.dst,A.one,wAdd]
  · change Bin.eval .add (s.reg 22) (s.reg 15)=_
    rw [A.tail,A.one,wAdd]
  · change Bin.eval .sub (s.reg 23) (s.reg 15)=_
    rw [A.len,A.one,wSub fit (by omega)];rfl

theorem Plane.mem (A : Plane s x d a j k) :
    (execute atom s).mem =
      ((s.write (word b d) (join (s.mem (word b d)) (s.mem (word b x)) k)).write
         (word b a) (spill (s.mem (word b x)) k)).mem := by
  change ((s.write (s.reg 21)
    (Bin.eval .bor (Bin.eval .band (s.mem (s.reg 21)) (s.reg 18))
      (Bin.eval .shl (s.mem (s.reg 20)) (s.reg 17)))).write (s.reg 22)
    (Bin.eval .shr (s.mem (s.reg 20)) (s.reg 19))).mem=_
  rw [A.src,A.dst,A.tail,A.mask,A.pos,A.remain]
  rfl

end WMI.GX.Net.Physical.Book.Link.Build.Compact

import WMI.PivotIndexRect
import WMI.PackedTail

/-! # One unaligned packet from two adjacent physical packets

This word-level shuffle uses two loads per plane, not one read per lane.
Bits outside the active lane width are masked out even when a packet
is narrower than a machine word. No scalar unpack occurs.
-/
namespace WMI.Packed.Slice
open WMI.RAM WMI.Packed.Walk
variable {b : ℕ}

def low (b n : ℕ) : Word b := word b (2^n-1)

def blend (x y : Word b) (off L : ℕ) : Word b :=
  Bin.eval .bor
    (Bin.eval .band (Bin.eval .shr x (word b off)) (low b (L-off)))
    (Bin.eval .shl y (word b (L-off)))

private theorem bandBit (x y : Word b) (i : Fin b) :
    (Bin.eval .band x y).val.testBit i.val = (x.val.testBit i.val && y.val.testBit i.val) := by
  simp only [Bin.eval,word_val,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_and]

private theorem orBit (x y : Word b) (i : Fin b) :
    (Bin.eval .bor x y).val.testBit i.val = (x.val.testBit i.val || y.val.testBit i.val) := by
  simp only [Bin.eval,word_val,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_or]

private theorem lowBit (i : Fin b) {k : ℕ} (hk : k≤b) :
    (low b k).val.testBit i.val=decide (i.val<k) := by
  unfold low
  have hp := Nat.pow_le_pow_right (show 0<2 by decide) hk
  have h' : 0 < 2^k := Nat.pow_pos (by decide)
  rw [word_exact (by omega),Nat.testBit_two_pow_sub_one]

private theorem rightBit (x : Word b) (i : Fin b) {k : ℕ} (hk : k<b) :
    (Bin.eval .shr x (word b k)).val.testBit i.val=x.val.testBit (k+i.val) := by
  rw [Bin.eval,word_exact (hk.trans Nat.lt_two_pow_self),ite_eq_left hk]
  simp only [word_val,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_shiftRight]

private theorem leftBit (x : Word b) (i : Fin b) {k : ℕ} (hk : k≤b) :
    (Bin.eval .shl x (word b k)).val.testBit i.val =
      (decide (k ≤ i.val) && x.val.testBit (i.val-k)) := by
  by_cases hh : k<b
  · rw [Bin.eval,word_exact (hh.trans Nat.lt_two_pow_self),ite_eq_left hh]
    simp only [word_val,Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_shiftLeft]
  · have he : k=b := by omega
    subst k
    rw [Bin.eval,word_exact Nat.lt_two_pow_self,ite_eq_right (Nat.lt_irrefl _)]
    have hn : ¬ b ≤ i.val := Nat.not_le_of_lt i.isLt
    simp [hn]

theorem blend_bit (x y : Word b) (i : Fin b) {off L : ℕ}
    (ho : off<L) (hL : L≤b) :
    (blend x y off L).val.testBit i.val =
      if i.val<L-off then x.val.testBit (off+i.val) else y.val.testBit (i.val-(L-off)) := by
  have hK : L-off ≤ b := by omega
  rw [blend,orBit,bandBit,lowBit _ hK,rightBit _ _ (ho.trans_le hL),leftBit _ _ hK]
  by_cases hi : i.val<L-off
  · simp [hi,Nat.not_le_of_lt hi]
  · simp [hi,Nat.le_of_not_gt hi]

theorem makeLow {k : ℕ} (hb : 0<b) (hk : k≤b) :
    Bin.eval .sub (Bin.eval .shl (word b 1) (word b k)) (word b 1) = low b k := by
  unfold low
  have ht : 1 < 2^b := by have : b < 2^b := Nat.lt_two_pow_self; omega
  have hk' : k < 2^b := hk.trans_lt Nat.lt_two_pow_self
  by_cases hc : k<b
  · rw [show Bin.eval .shl (word b 1) (word b k) = word b (2^k) by
      rw [Bin.eval,word_exact hk',word_exact ht,ite_eq_left hc,Nat.one_shiftLeft]]
    rw [wSub (Nat.pow_lt_pow_right (by decide) hc) (Nat.one_le_pow _ _ (by decide))]
  · have hEq : k=b := by omega
    subst k
    rw [show Bin.eval .shl (word b 1) (word b b) = word b 0 by
      rw [Bin.eval,word_exact Nat.lt_two_pow_self,ite_eq_right (Nat.lt_irrefl _)]]
    rw [Bin.eval,word_exact (by omega : 0<2^b),word_exact ht,Nat.zero_add]

end WMI.Packed.Slice


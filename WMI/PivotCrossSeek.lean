import WMI.PackedSliceRadix
import WMI.PivotCrossBoot

/-! # Load the two physical pointers for this specific target interval -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b q rows k p L old lease scratch dst up lp ls rp rs zp zs rowList terms : ℕ}
  {start table positions : ℕ} {s : State b}

def seekTarget (q : ℕ) : List Op :=
  [.lit 239 q,.lit 240 2,.alu .mul 241 236 240,.alu .add 241 237 241,.load 242 241,
   .lit 243 1,.alu .add 241 241 243,.load 228 241,.alu .mul 242 242 239,
   .alu .add 218 218 242,.alu .add 212 212 242]

/-- The Step can build its coordinate table once using `Slice.radix_exec`.
A cut uses only two table reads and nine scalar instructions to derive
the packet pointers and shift; no scan of the preceding targets. -/
theorem seekTarget_exec
    (A : Plan s rows k p L old lease scratch dst up lp ls rp rs zp zs rowList terms)
    (idx : s.reg 236=word b start) (base : s.reg 237=word b table)
    (H : Slice.Coordinate s table positions L 0) (valid : start<positions) :
    let t := execute (seekTarget q) s
    Exec (block (seekTarget q)) s 11 t ∧ t.mem=s.mem ∧
      Plan t rows k p L (start%L) lease scratch dst up lp ls (rp+(start/L)*q) rs
        (zp+(start/L)*q) zs rowList terms := by
  intro t
  have hi := H start valid
  have Hq : s.mem (word b (table+start*2))=word b (start/L) := by
    simpa [Nat.mul_comm start 2] using hi.1
  have Hr : s.mem (word b (table+start*2+1))=word b (start%L) := by
    simpa [Nat.mul_comm start 2] using hi.2
  refine ⟨block_exec _ _,rfl,⟨A.rows,A.history,A.packets,A.lanes,?_,A.lease,A.scratch,A.dest,A.scale,
    A.left,A.leftStride,?_,A.rightStride,?_,A.baseStride,A.rowList,A.termList⟩⟩
  · change s.mem (Bin.eval .add
      (Bin.eval .add (s.reg 237) (Bin.eval .mul (s.reg 236) (word b 2))) (word b 1))=_
    rw [idx,base,wMul,wAdd,wAdd,Hr]
  · change Bin.eval .add (s.reg 218)
      (Bin.eval .mul (s.mem (Bin.eval .add (s.reg 237)
        (Bin.eval .mul (s.reg 236) (word b 2)))) (word b q))=_
    rw [A.right,idx,base,wMul,wAdd,Hq,wMul,wAdd]
  · change Bin.eval .add (s.reg 212)
      (Bin.eval .mul (s.mem (Bin.eval .add (s.reg 237)
        (Bin.eval .mul (s.reg 236) (word b 2)))) (word b q))=_
    rw [A.base,idx,base,wMul,wAdd,Hq,wMul,wAdd]

end WMI.PivotCache.CrossBlock


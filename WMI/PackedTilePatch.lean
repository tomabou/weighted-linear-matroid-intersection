import WMI.PackedTileLoop
import WMI.PivotPlaneRect

/-! Scatter a genuine tiled product back to the fixed original packet
coordinates and accumulate it into the corresponding result slice.
The output stride of the actual kernel, including padding, is read
from its return registers. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {F : Type} [Field F] {b q i j r w dst src scratch ds ss : ℕ}
variable {s t : State b} (enc : F ≃ Fin q)

def patchPrep (q : ℕ) : List Op :=
  [.lit 138 q,.alu .mul 140 214 232,.alu .add 140 231 140,
    .alu .mul 142 219 138,.alu .add 140 140 142,.mov 141 149,.mov 142 232,.mov 143 150,
    .mov 144 216,.mov 145 221,.mov 146 233,.lit 147 1]

def patch : Cmd := Cmd.seq (block (patchPrep q)) (PlaneRect.rect enc)

structure PatchArgs (s : State b) (i j r w dst src scratch ds ss : ℕ) : Prop where
  row : s.reg 214=word b i
  col : s.reg 219=word b j
  width : s.reg 221=word b w
  height : s.reg 216=word b r
  result : s.reg 231=word b dst
  pitch : s.reg 232=word b ds
  scratch : s.reg 233=word b scratch
  prod : s.reg 149=word b src
  stride : s.reg 150=word b ss

theorem PatchArgs.ready (H : PatchArgs s i j r w dst src scratch ds ss) :
    PlaneRect.Registers (execute (patchPrep q) s) (dst+i*ds+j*q) src scratch r w ds ss := by
  refine ⟨?_,H.prod,H.pitch,H.stride,H.height,H.width,H.scratch,rfl⟩
  change Bin.eval .add
    (Bin.eval .add (s.reg 231) (Bin.eval .mul (s.reg 214) (s.reg 232)))
    (Bin.eval .mul (s.reg 219) (word b q))=_
  rw [H.result,H.row,H.pitch,H.col,wMul,wAdd,wMul,wAdd]

theorem patch_exec (H : PatchArgs s i j r w dst src scratch ds ss)
    (G : PlaneRect.Room b q (dst+i*ds+j*q) src scratch r w ds ss) :
    ∃ t, Exec (patch enc) s (12+PlaneRect.rectCost q r w) t ∧
      PlaneRect.RectFrame s t (dst+i*ds+j*q) ds r w q scratch ∧
      ∀ (lane : Fin b) (A B : Matrix (Fin r) (Fin w) F),
        Call.RowsAt enc s lane (dst+i*ds+j*q) ds A → Call.RowsAt enc s lane src ss B →
        Call.RowsAt enc t lane (dst+i*ds+j*q) ds (A+B) := by
  obtain ⟨t,E,P,out⟩ := PlaneRect.rect_exec enc (H.ready (q:=q)) G
  refine ⟨t,.seq (block_exec _ _) E,P,fun lane A B ha hb u v => ?_⟩
  exact out u.val u.isLt v.val v.isLt lane (A u v) (B u v) (ha u v) (hb u v)

end WMI.Packed.Tile

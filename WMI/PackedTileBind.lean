import WMI.PackedTileSetup
import WMI.PackedTileAccumulate

/-! The per-tile bridge computes all matmul and strided accumulation
addresses from the live three axis counters and the original header. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {b q p k w a c d i j h U V C tmp lease cap' : ℕ} {s : State b}

structure Static (s : State b) (p k w U V C tmp lease : ℕ) : Prop where
  rows : s.reg 240=word b p
  depth : s.reg 241=word b k
  cols : s.reg 242=word b w
  left : s.reg 243=word b U
  right : s.reg 244=word b V
  result : s.reg 245=word b C
  scratch : s.reg 246=word b tmp
  tile : s.reg 247=word b lease

structure Current (s : State b) (i j h a d c cap' : ℕ) : Prop where
  row : s.reg 214=word b i
  rows : s.reg 216=word b a
  cap : s.reg 217=word b cap'
  col : s.reg 219=word b j
  cols : s.reg 221=word b c
  inner : s.reg 224=word b h
  depth : s.reg 226=word b d

def bind (q : ℕ) : List Op :=
  [.lit 90 q,.alu .mul 231 241 90,.alu .mul 233 242 90,
    .alu .mul 230 214 231,.alu .add 230 243 230,
    .alu .mul 91 224 90,.alu .add 230 230 91,
    .alu .mul 232 224 233,.alu .add 232 244 232,
    .alu .mul 91 219 90,.alu .add 232 232 91,
    .alu .mul 140 214 233,.alu .add 140 245 140,.alu .add 140 140 91,
    .mov 142 233,.mov 144 216,.mov 145 221,.mov 146 246,.lit 147 1,
    .mov 255 247,.mov 120 217,.lit 124 0,.alu .mul 125 216 226,
    .alu .mul 50 226 221,.alu .add 50 125 50,
    .mov 127 216,.mov 128 226,.mov 129 221]

theorem bind_args (S : Static s p k w U V C tmp lease) (H : Current s i j h a d c cap') :
    let t := execute (bind q) s
    Call.Args t (word b lease) (a*d+d*c) cap' 0 (a*d) a d c ∧
      Ports t (U+i*(k*q)+h*q) (k*q) (V+h*(w*q)+j*q) (w*q) ∧
      PanelKernel.Patch t (C+i*(w*q)+j*q) tmp a c (w*q) := by
  intro t
  have CK : t.reg 233=word b (w*q) := by
    change Bin.eval .mul (s.reg 242) (word b q)=_
    rw [S.cols,wMul]
  have AK : t.reg 231=word b (k*q) := by
    change Bin.eval .mul (s.reg 241) (word b q)=_
    rw [S.depth,wMul]
  have X : t.reg 125=word b (a*d) := by
    change Bin.eval .mul (s.reg 216) (s.reg 226)=_
    rw [H.rows,H.depth,wMul]
  have Y : t.reg 50=word b (a*d+d*c) := by
    change Bin.eval .add (t.reg 125) (Bin.eval .mul (s.reg 226) (s.reg 221))=_
    rw [X,H.depth,H.cols,wMul,wAdd]
  refine ⟨⟨S.tile,Y,H.cap,rfl,X,H.rows,H.depth,H.cols⟩,⟨?_,AK,?_,CK⟩,
    ⟨?_,CK,H.rows,H.cols,S.scratch,rfl⟩⟩
  · change Bin.eval .add
      (Bin.eval .add (s.reg 243) (Bin.eval .mul (s.reg 214) (t.reg 231)))
      (Bin.eval .mul (s.reg 224) (word b q))=_
    rw [S.left,H.row,AK,H.inner,wMul,wAdd,wMul,wAdd]
  · change Bin.eval .add
      (Bin.eval .add (s.reg 244) (Bin.eval .mul (s.reg 224) (t.reg 233)))
      (Bin.eval .mul (s.reg 219) (word b q))=_
    rw [S.right,H.inner,CK,H.col,wMul,wAdd,wMul,wAdd]
  · change Bin.eval .add
      (Bin.eval .add (s.reg 245) (Bin.eval .mul (s.reg 214) (t.reg 233)))
      (Bin.eval .mul (s.reg 219) (word b q))=_
    rw [S.result,H.row,CK,H.col,wMul,wAdd,wMul,wAdd]

end WMI.Packed.Tile

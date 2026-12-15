import WMI.GXExportSignals
import WMI.GXExportReady

/-! # Loading the gather, transpose and repack ABIs -/
namespace WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

def pick (side : Bool) : List Op :=
  [.alu .add 40 (if side then 233 else 232) 102,.lit 49 (if side then 2 else 0),
   .alu .add 50 78 49,.load 41 50,.lit 46 1,.alu .add 50 50 46,.load 50 50,
   .lit 49 22,.alu .add 49 50 49,.load 42 49,.lit 49 19,.alu .add 49 50 49,
   .load 43 49,.mov 44 70,.mov 45 140]
def swap : List Op :=
  [.mov 6 70,.mov 7 71,.mov 8 140,.mov 9 102,.mov 12 72,.mov 13 77,
   .mov 16 79,.mov 17 80]
def dense (side : Bool) : List Op :=
  [.mov 30 (if side then 70 else 71),.mov 31 (if side then 74 else 73),
   .mov 32 77,.mov 33 79,.mov 34 136,
   .alu .add 35 (if side then 102 else 140) 79,.lit 39 1,
   .alu .sub 35 35 39,.alu .shr 35 35 80,.alu .mul 36 35 77,
   .mov 37 (if side then 76 else 75),.mov 38 (if side then 140 else 102)]

theorem pick_ready (I : Present P Z B s H hb) (key : Z.keys=ptr 8 n)
    (C : Pins P r n H s) (side : Bool) :
    Select.Args (execute (pick side) s) (addr r n side) (Z.data side).map
      (Z.data side).base (Rows.stride r q (2^H)) (plan P r n b).base (n+r) := by
  let y := Bin.eval .add (s.reg 78) (word b (if side then 2 else 0))
  have iy : y=word b (Z.keys+(if side then 2 else 0)) := by
    unfold y;rw [C.map,←key,wAdd]
  have hd : s.mem (Bin.eval .add y (word b 1))=word b (Z.data side).headerAddr := by
    rw [iy,wAdd];exact (I.keys side).2
  refine ⟨?_,?_,?_,?_,C.gather,C.count,rfl⟩
  · change Bin.eval .add (s.reg (if side then 233 else 232)) (s.reg 102)=_
    rw [C.index,C.rank,wAdd];rfl
  · change s.mem y=_
    rw [iy];exact (I.keys side).1
  · change s.mem (Bin.eval .add (s.mem (Bin.eval .add y (word b 1))) (word b 22))=_
    rw [hd,wAdd];exact (I.one side).refresh.base
  · change s.mem (Bin.eval .add (s.mem (Bin.eval .add y (word b 1))) (word b 19))=_
    rw [hd,wAdd];exact (I.one side).append.strideWord

theorem swap_ready (C : Pins P r n H s) :
    Planes.Args (execute swap s) (plan P r n b).base (middle P r n b)
      (tile P r n b) q H (n+r) r :=
  ⟨C.gather,C.transposed,C.count,C.rank,C.work,C.field,C.lanes,C.depth⟩

def chunks (s : State b) (side : Bool) :=
  Bin.eval .shr (Bin.eval .sub (Bin.eval .add
    (s.reg (if side then 102 else 140)) (s.reg 79)) (word b 1)) (s.reg 80)

theorem read_chunks (R : Safe P Z b H) (C : Pins P r n H s) (side : Bool) :
    chunks s side=word b (Rows.parts (if side then r else n+r) (2^H)) := by
  have hi := (Nat.lt_two_pow_self (n:=H)).trans_le R.room.hB
  have fit : (if side then r else n+r)+2^H < 2^b := by
    cases side
    · exact R.basic.2.1
    · exact R.basic.2.2.1
  have nz := Nat.two_pow_pos H
  have bit : s.reg (if side then 102 else 140)=word b (if side then r else n+r) :=
    by cases side;exact C.count;exact C.rank
  unfold chunks
  rw [bit,C.lanes,C.depth,wAdd,wSub fit (by omega),Bin.eval,
    word_exact (hi.trans Nat.lt_two_pow_self),word_exact (by omega),ite_eq_left hi,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem dense_ready (R : Safe P Z b H) (C : Pins P r n H s) (side : Bool) :
    Compact.Args (execute (dense side) s)
      (if side then (plan P r n b).base else middle P r n b)
      ((plan P r n b).support side) q (2^H)
      (if side then n+r else r) (if side then r else n+r) := by
  have ct := read_chunks R C side
  refine ⟨?_,?_,C.field,C.lanes,C.bits,?_,?_,?_,?_⟩
  · cases side;exact C.transposed;exact C.gather
  · cases side;exact C.left;exact C.right
  · cases side <;> exact ct
  · have got : Bin.eval .mul (chunks s side) (s.reg 77) =
        word b (Rows.stride (if side then r else n+r) q (2^H)) := by
      rw [ct,C.field,wMul];rfl
    cases side <;> exact got
  · cases side;exact C.pitch₀;exact C.pitch₁
  · cases side;exact C.rank;exact C.count

end WMI.PivotCache.Rebase.Register.Export

import WMI.CostReducedDualBoot
import WMI.CostReducedFirstPlanes

/-! Executable cold compact entry from low matrices to the full
resident dual-cache representation. The transpose scratch temporarily
uses r190; the real digit counter is stashed and restored explicitly. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.PivotCache.TwinDual
noncomputable section
variable {F : Type} [Field F] {q b r n g h d : ℕ} {a : Problem F r n} {e : F ≃ Fin q}
variable {s t : State b} {η : ℝ} {P : Twin.Engines e η g h}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

private theorem combines (j : Reg) (xs ys : List Op) :
    Rows.saves j (block (xs++ys))=(Rows.saves j (block xs) && Rows.saves j (block ys)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [block,Rows.saves,ih,Bool.and_assoc]

private theorem pow_saved (d : ℕ) (j : Reg) (h : j≠185) :
    Rows.saves j (block (WMI.Cost.AspectGate.power d))=true := by
  induction d with
  | zero => simp [WMI.Cost.AspectGate.power,block,Rows.saves,Rows.silent,h]
  | succ d ih => simp [WMI.Cost.AspectGate.power,combines,ih,block,Rows.saves,Rows.silent,h]

private theorem cold_saved (j : Reg) (hj : j=191 ∨ j=192 ∨ j=197) :
    Rows.saves j (Cold.Enter.code P)=true := by
  have T : Rows.saves j (WMI.StepTranspose.Planes.code q)=true :=
    ReverseRefresh.transpose_saves _ _ (by unfold ReverseRefresh.Stable; rcases hj with rfl|rfl|rfl <;> decide)
  have neg : j≠185 := by rcases hj with rfl|rfl|rfl <;> decide
  rcases hj with rfl|rfl|rfl <;>
    simp [Cold.Enter.code,Cold.Meta.code,Cold.Meta.calcOps,Cold.Meta.rawInto,Cold.Meta.high,
      Cold.Meta.writeOps,Cold.Meta.dumpAt,Cold.Meta.keyRegs,Cold.Meta.leftRegs,
      Cold.Meta.rightRegs,Cold.Meta.dims,Cold.Meta.low,Cold.code,Cold.half,keysCode,
      keysBoot,ReverseEager.loadMeta,ReverseRefresh.code,ReverseRefresh.pin,
      ReverseRefresh.setup,ReverseRefresh.free,Bank.restore,Bank.position,Bank.move,Bank.dump,Bank.fill,
      Bank.regs,combines,pow_saved,block,Rows.saves,Rows.silent,T]

def guardedEntry (P : Twin.Engines e η g h) : Cmd :=
  .seq (.op (.mov 197 190)) (.seq (Cold.Enter.code P) (.op (.mov 190 197)))

theorem guardedEntry_exec {B : Twin.Book F r keep.card} {hb : 1≤b}
    (A : Cold.Enter.Bare P B s 0 hb (identityOrder r keep.card))
    (empty : B.Empty) (L : s.reg 247=word b 1) (H : s.reg 246=word b 0)
    (text : (Cold.Enter.code P).span<2^b) :
    ∃ t cnt, Exec (guardedEntry P) s cnt t ∧
      cnt≤Cold.Meta.ticks g h (PlaceFixed.edge P)+Cold.fee q r keep.card 0 g h 8+1 ∧
      Present P (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) B t 0 hb ∧
      (∀ v : Word b, v.val<SlotsInit.stop r keep.card ∨
        stop (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) q 0≤v.val → t.mem v=s.mem v) ∧
      (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  let v := (Op.mov 197 190).exec s
  have K : Cold.Enter.Bare P B v 0 hb (identityOrder r keep.card) :=
    ⟨A.room,A.rows,A.cols,fun x=>(A.planes x).frame (fun _ _ _=>rfl),
      fun x=>Twin.tag_frame (A.labels x) (fun _ _ _=>rfl),
      fun x=>(A.pos x).frame (fun _ _ _=>rfl),A.eval⟩
  obtain ⟨w,j,E,_,J,T,M,_⟩ := Cold.Enter.exec K empty L H text
  let t := (Op.mov 190 197).exec w
  have V : Present P (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) B t 0 hb :=
    ⟨T.room,T.rows,T.cols,T.keys,fun x => T.room.one_mem (T.one x) (fun _ _=>rfl)⟩
  have ht (z : Reg) (h : z=191 ∨ z=192 ∨ z=197) : w.reg z = v.reg z :=
    Rows.saved E z (cold_saved z h)
  exact ⟨t,1+(j+1),.seq .op (.seq E .op),by omega,V,fun a H=>M a H,
    ht 197 (by simp),ht 191 (by simp),ht 192 (by simp)⟩

end
end WMI.Cost.WideOuter.Reduced

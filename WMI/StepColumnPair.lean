import WMI.StepColumnRecodePins
import WMI.PivotTwinDualCold

/-! Install both Step permutations from a native per-bank descriptor in
the same fixed command. Descriptors contain only geometry/addresses;
the absolute forward tapes and their inverses are real mutable memory.
The former bases are not scanned scalarly. -/
namespace WMI.PivotCache.TwinDual.Recode
set_option maxRecDepth 4096
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)

variable {F : Type} [Field F] {b q r n H g h addr : ℕ} {s t : State b}
  {B : Book F r n} {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h}
  {Z : Layout r n} {hb : 2^H≤b}

def withOrder (Z : Layout r n) (order : Bool → Fin (cols r n) ≃ Fin (cols r n)) : Layout r n :=
  ⟨fun x => {(Z.data x) with perm := order x},Z.keys⟩

theorem room_order {order : Bool → Fin (cols r n) ≃ Fin (cols r n)}
    (R : Room P Z H b) : Room P (withOrder Z order) H b := by
  exact ⟨R.old,R.hB,R.width,R.qfit,R.rfit,R.keylow,R.keyhigh,R.mapLow,R.mapHi,
    R.metaLow,R.metaHi,R.nativeGap,R.reverseGap,R.split,R.ts,R.ts',R.pack,R.ut,
    R.temp,R.tm,R.planes,R.fit⟩

structure Slabs where
  fwd : ℕ
  relative : ℕ
  dst : ℕ
  trans : ℕ
  gather : ℕ
  tile : ℕ
  packets : ℕ

def fields : List Reg := [64,65,66,67,68,69,70,71,72,73,74,75,241,243,244,245]
def pointer (a : ℕ) (x : Bool) := a+16*x.toNat
def load (x : Bool) : List Op :=
  [.lit 89 1,.lit 90 (16*x.toNat),.alu .add 90 129 90] ++ Bank.fill fields

def savePins : List Op := [.mov 126 190,.mov 127 191,.mov 128 192]
def restorePins : List Op := [.mov 190 126,.mov 191 127,.mov 192 128]

def half (q : ℕ) (x : Bool) : Cmd := .seq (block (load x)) (ColumnRecode.code q)
def command (q : ℕ) : Cmd :=
  .seq (block savePins) (.seq (half q false) (.seq (half q true) (block restorePins)))

abbrev SideArgs (Z : Layout r n) (x : Bool) (L : Slabs) (v : State b)
    (q H g h : ℕ) :=
  ColumnRecode.Args v (Z.data x).map L.fwd L.relative L.dst L.trans L.gather L.tile L.packets
    q H r (cols r n) (side g h x) n

abbrev SideRoom (Z : Layout r n) (x : Bool) (L : Slabs) (b q H g h : ℕ)
    (order : Fin (cols r n) ≃ Fin (cols r n)) :=
  ColumnRecode.Room b (Z.data x).map L.fwd L.relative L.dst L.trans L.gather L.tile L.packets
    q H r (cols r n) (side g h x) n (Z.data x).perm order

abbrev SideFrame (Z : Layout r n) (x : Bool) (L : Slabs) (s t : State b) (q H g h : ℕ) :=
  ColumnRecode.Frame s t (Z.data x).map L.fwd L.relative L.dst L.trans L.gather L.tile L.packets
    q H r (cols r n) (side g h x) n

def Descriptor (Z : Layout r n) (L : Slabs) (s : State b) (a : ℕ) (x : Bool) (q H g h : ℕ) :=
  ∃ z, Bank.Archive z s (pointer a x) fields ∧ SideArgs Z x L z q H g h

theorem load_preserves (x : Bool) (j : Reg) (h : 125≤j.val ∧ j.val≤129) :
    Rows.saves j (block (load x))=true := by
  have ne (i : Reg) (hi : i.val < 125 ∨ 129 < i.val) : j≠i := by intro e;subst i;omega
  cases x <;>
    simp [load,fields,Bank.fill,block,Rows.saves,Rows.silent,ne 89 (by decide),ne 90 (by decide),
      ne 64 (by decide),ne 65 (by decide),ne 66 (by decide),ne 67 (by decide),ne 68 (by decide),
      ne 69 (by decide),ne 70 (by decide),ne 71 (by decide),ne 72 (by decide),ne 73 (by decide),
      ne 74 (by decide),ne 75 (by decide),ne 241 (by decide),ne 243 (by decide),
      ne 244 (by decide),ne 245 (by decide)]

theorem half_saves (q : ℕ) (x : Bool) (j : Reg) (h : 125≤j.val ∧ j.val≤129) :
    Rows.saves j (half q x)=true := by
  simp [half,Rows.saves,load_preserves x j h,ColumnRecode.saves q j (by omega)]

theorem load_exec {x : Bool} {L : Slabs}
    (J : s.reg 129=word b addr) (D : Descriptor Z L s addr x q H g h) :
    let t := execute (load x) s
    Exec (block (load x)) s 35 t ∧ t.mem=s.mem ∧ SideArgs Z x L t q H g h := by
  obtain ⟨z,ar,AD⟩ := D
  let v := execute [.lit 89 1,.lit 90 (16*x.toNat),.alu .add 90 129 90] s
  have V : Bank.At v (pointer addr x) := by
    refine ⟨rfl,?_⟩
    change Bin.eval .add (s.reg 129) (word b (16*x.toNat))=_
    rw [J,wAdd]
    rfl
  have good : Bank.Safe fields := by unfold Bank.Safe fields;decide
  obtain ⟨mem,FR⟩ := Bank.fill_exec fields good (by decide) V ar
  have fix (j : Reg) (h : j∈fields) : (execute (Bank.fill fields) v).reg j=z.reg j := by
    have hn := (good j h).2
    rw [FR j hn,ite_eq_left h]
  intro t
  have mon (j : Reg) (h : j∈fields) : t.reg j=z.reg j := by
    change (execute (load x) s).reg j=_
    rw [load,execute_append]
    exact fix j h
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · exact block_exec _ _
  · change (execute (load x) s).mem=_
    rw [load,execute_append]
    exact mem
  · constructor
    all_goals rw [mon _ (by decide)]
    all_goals first | exact AD.map.inverse | exact AD.map.forward | exact AD.map.output | exact AD.map.count
  · constructor
    all_goals rw [mon _ (by decide)]
    all_goals first | exact AD.reorder.src | exact AD.reorder.dst | exact AD.reorder.transpose | exact AD.reorder.gather | exact AD.reorder.work | exact AD.reorder.planes | exact AD.reorder.depth | exact AD.reorder.lanes | exact AD.reorder.rows | exact AD.reorder.cols | exact AD.reorder.rowIDs | exact AD.reorder.colIDs

theorem half_exec {x : Bool} {L : Slabs} {order : Fin (cols r n) ≃ Fin (cols r n)}
    (J : s.reg 129=word b addr) (D : Descriptor Z L s addr x q H g h)
    (R : SideRoom Z x L b q H g h order)
    (A : Cold.PrimalSide e Z B s g h H hb x)
    (T : Position.Forward s L.fwd order) (zero : B.Empty) :
    ∃ t k, Exec (half q x) s k t ∧ k≤35+ColumnRecode.debit q H r (cols r n) ∧
      Position.Image t (Z.data x).map order ∧
      Bank.Suspended e (CrossBlock.permute order (B.cache x)) t
        (Nat.two_pow_pos H) hb (side g h x) n ∧ SideFrame Z x L s t q H g h := by
  let v := execute (load x) s
  obtain ⟨go,hm,args⟩ := load_exec J D
  have S := A.packed.frame (t:=v) (fun a _ _ => congrFun hm a)
  have O := A.pos.frame (t:=v) (fun a _ _ => congrFun hm a)
  have F : Position.Forward v L.fwd order := fun j => (congrFun hm _).trans (T j)
  obtain ⟨t,k,run,debit,inv,bank,fr⟩ := ColumnRecode.exec args R O F S (zero x)
  exact ⟨t,35+k,.seq go run,by omega,inv,bank,
    fun a hx hu hp hs hw ha hc hd => (fr a hx hu hp hs hw ha hc hd).trans (congrFun hm a)⟩

end WMI.PivotCache.TwinDual.Recode

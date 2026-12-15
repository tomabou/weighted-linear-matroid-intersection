import WMI.StepColumnRelative
import WMI.CostReducedCopy
import WMI.PivotCrossReverseBase

/-! # Commit a Step column permutation without overwriting adjacent ROM
The final tiled transpose is permitted to write padding and guard rows
only in a disjoint temporary bank. A subsequent native exact copy writes
precisely the live compact row slab, not the padded transpose envelope.
-/
namespace WMI.StepTranspose.ColumnCommit
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache
open WMI.Cost.WideOuter
variable {F : Type} {b q H z y p d a c w rp cp : ℕ} {s v t : State b}

def words (q H z y : ℕ) := z*Rows.stride y q (2^H)

def boot : List Op :=
  [.mov 150 65,.mov 151 64,.lit 152 1,.lit 155 1,
   .alu .add 153 73 71,.alu .sub 153 153 155,.alu .shr 153 153 70,
   .alu .mul 153 153 69,.alu .mul 153 153 72]

def code (q : ℕ) : Cmd :=
  .seq (PriorityColumns.command q) (.seq (block boot) ReducedCopy.code)

def fee (q H z y : ℕ) :=
  PriorityColumns.cost q H z y+10+7*words q H z y

structure Room (b p d a c w rp cp q H z y : ℕ) (ρ : Fin y → Fin y) : Prop where
  reorder : PriorityColumns.Room b p d a c w rp cp q H z y ρ
  copy : ReducedCopy.Room b d p 1 (words q H z y)

theorem args {ρ : Fin y → Fin y} (A : PriorityColumns.Args v p d a c w rp cp q H z y)
    (R : Room b p d a c w rp cp q H z y ρ) :
    ReducedCopy.Args (execute boot v) d p 1 (words q H z y) := by
  have lane := R.reorder.first.lanes
  have yfit := R.reorder.first.xyy
  have hB : H<b := (Nat.lt_two_pow_self (n:=H)).trans_le lane
  have Hp : H<2^b := hB.trans (Nat.lt_two_pow_self (n:=b))
  have hpos : 1≤y+2^H := (Nat.two_pow_pos H).trans_le (Nat.le_add_left _ _)
  have hsum : y+2^H-1<2^b := by omega
  have P : Bin.eval .shr (Bin.eval .sub (Bin.eval .add (v.reg 73) (v.reg 71)) (word b 1))
      (v.reg 70)=word b (Rows.parts y (2^H)) := by
    rw [A.cols,A.lanes,A.depth,wAdd,wSub yfit hpos]
    change (if (word b H).val < b then word b ((word b (y+2^H-1)).val >>> (word b H).val)
      else word b 0) = _
    rw [word_exact Hp,word_exact hsum,ite_eq_left hB,Nat.shiftRight_eq_div_pow]
    rfl
  refine ⟨A.dst,A.src,rfl,?_,rfl⟩
  change Bin.eval .mul (Bin.eval .mul
    (Bin.eval .shr (Bin.eval .sub (Bin.eval .add (v.reg 73) (v.reg 71)) (word b 1)) (v.reg 70))
    (v.reg 69)) (v.reg 72)=_
  rw [P,A.planes,A.rows,wMul,wMul,words,Rows.stride,Nat.mul_comm z]

theorem move_image (e : F ≃ Fin q) (hb : 2^H≤b) (X : Fin z → Fin y → F)
    (I : Planes.FieldImage e v d H z y hb X)
    (D : ∀ j<words q H z y, t.mem (word b (p+j))=v.mem (word b (d+j*1))) :
    Planes.FieldImage e t p H z y hb X := by
  intro i j x
  have J := I i j x
  let k := j.val/(2^H)
  have hk : k<Rows.parts y (2^H) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos H)).mpr
    (j.isLt.trans_le (Rect.cover y _ (Nat.two_pow_pos H)))
  have hi := i.isLt
  have hx := (e x).isLt
  have hrow : i.val*(Rows.parts y (2^H))+k<z*(Rows.parts y (2^H)) := by
    have H := Nat.mul_le_mul_right (Rows.parts y (2^H)) (show i.val+1≤z by omega)
    rw [Nat.add_mul,Nat.one_mul] at H
    omega
  have hcol : (i.val*(Rows.parts y (2^H))+k)*q+(e x).val<words q H z y := by
    unfold words Rows.stride
    rw [← Nat.mul_assoc]
    have H := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hrow)
    rw [Nat.succ_mul] at H
    omega
  have B := D _ hcol
  rw [Nat.mul_one] at B
  unfold hit slot Rect.slot at J ⊢
  change ((t.mem (Bin.eval .add (word b (p+(i.val*(Rows.parts y (2^H))+k)*q))
    (word b (e x).val))).val.testBit (j.val%(2^H))=true ↔ x=X i j)
  change ((v.mem (Bin.eval .add (word b (d+(i.val*(Rows.parts y (2^H))+k)*q))
    (word b (e x).val))).val.testBit (j.val%(2^H))=true ↔ x=X i j) at J
  rw [wAdd,Nat.add_assoc,B,←Nat.add_assoc,←wAdd]
  exact J

def Frame (s t : State b) (p d a c w q H z y : ℕ) : Prop :=
  ∀ x : Word b, (x.val<p ∨ p+words q H z y≤x.val) →
    (x.val<w ∨ w+2^H≤x.val) →
    (x.val<a ∨ Planes.endDst a q H z y≤x.val) →
    (x.val<c ∨ c+y*(Rows.parts z (2^H)*q)≤x.val) →
    (x.val<d ∨ Planes.endDst d q H y z≤x.val) → t.mem x=s.mem x

theorem exec (e : F ≃ Fin q) (ρ : Fin y → Fin y) (X : Fin z → Fin y → F)
    (A : PriorityColumns.Args s p d a c w rp cp q H z y) (R : Room b p d a c w rp cp q H z y ρ)
    (RI : IndexCopy.Index s rp y (PriorityRows.ids ρ))
    (CI : IndexCopy.Index s cp (Rows.parts z (2^H)) id)
    (I : Planes.FieldImage e s p H z y R.reorder.first.lanes X) :
    ∃ t k, Exec (code q) s k t ∧ k≤fee q H z y ∧
      Planes.FieldImage e t p H z y R.reorder.first.lanes (fun i j => X i (ρ j)) ∧
      Frame s t p d a c w q H z y := by
  obtain ⟨v,k,go,hk,VI,fr⟩ := PriorityColumns.exec e ρ X A R.reorder RI CI I
  let x := execute boot v
  have K (j : Reg) (h : 64≤j.val ∧ j.val≤75) : v.reg j=s.reg j :=
    Rows.saved go j (PriorityColumns.abi_saves q j h)
  have W : PriorityColumns.Args v p d a c w rp cp q H z y := by
    constructor
    all_goals rw [K _ (by decide)]
    all_goals first | exact A.src | exact A.dst | exact A.transpose | exact A.gather | exact A.work | exact A.planes | exact A.depth | exact A.lanes | exact A.rows | exact A.cols | exact A.rowIDs | exact A.colIDs
  obtain ⟨t,copy,keep,_,cells⟩ := ReducedCopy.copy (args W R) R.copy
  have out := move_image (v:=x) e R.reorder.first.lanes _ (show Planes.FieldImage e x d H z y
    R.reorder.first.lanes _ from VI) cells
  refine ⟨t,k+(9+(1+7*words q H z y)),.seq go (.seq (block_exec _ _) copy),
    by unfold fee;omega,out,?_⟩
  intro addr hp hw ha hc hd
  exact (keep addr hp).trans (fr addr hw ha hc hd)

end WMI.StepTranspose.ColumnCommit

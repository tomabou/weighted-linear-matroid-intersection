import WMI.CostProfileZero
import WMI.TensorSortedInput

/-! Native root-row padding in the actual allocated footprint, followed
by the precise padded-matrix resident invariant. -/
namespace WMI.Cost.ProfileDriver.Zero
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Input WMI.TensorPrune.Order
open WMI.Cost.Merge (Frame)
variable {F : Type} [Field F] {b q r n h z bits : ℕ} {s : State b}

def begin (q : ℕ) : List Op :=
  [.lit 159 1,.lit 161 0,.load 164 161,.alu .mul 164 164 164,
   .alu .sub 165 232 159,.alu .sub 157 165 164,.alu .mul 157 157 233,.lit 158 q,
   .alu .mul 164 164 233,.alu .mul 164 164 158,.alu .add 162 230 159,.load 162 162,
   .alu .add 156 162 164,.alu .shl 160 159 234,.alu .sub 160 160 159]

def atStart (v : Geometry) (q r n : ℕ) := v.tensor+(r*r)*(packets v n*q)
def count (v : Geometry) (r n z : ℕ) := (z-r*r)*packets v n

def code (e : F ≃ Fin q) :=
  Cmd.seq (block (begin q)) (fill e)

theorem begin_exact (v : Geometry)
    (H : Header (Boot.layout v q n z h bits) s) (rank : s.mem (word b 0)=word b r)
    (ptr : s.mem (word b ((Boot.layout v q n z h bits).ptr 1))=word b v.tensor)
    (hrz : r*r≤z) (hz : z+1<2^b) (hL : v.lanes≤b) (hb : 0<b) :
    Ready (execute (begin q) s) (atStart v q r n) (count v r n z) q v.lanes := by
  let a := execute (begin q) s
  have r2 : Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 0)) = word b (r*r) := by
    rw [rank,wMul]
  have Z : Bin.eval .sub (s.reg 232) (word b 1) = word b z := by
    rw [H.slots]
    change Bin.eval .sub (word b (z+1)) (word b 1) = _
    rw [wSub hz (by omega)];rfl
  have gate : s.mem (Bin.eval .add (s.reg 230) (word b 1)) = word b v.tensor := by
    rw [H.metadata,wAdd]
    exact ptr
  refine ⟨?_,?_,rfl,rfl,?_,rfl⟩
  · change Bin.eval .add (s.mem (Bin.eval .add (s.reg 230) (word b 1)))
      (Bin.eval .mul (Bin.eval .mul (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 0)))
        (s.reg 233)) (word b q)) = _
    rw [gate,r2,H.packets,wMul,wMul,wAdd]
    change word b (v.tensor+r*r*packets v n*q) = word b (v.tensor+r*r*(packets v n*q))
    rw [Nat.mul_assoc]
  · change Bin.eval .mul (Bin.eval .sub (Bin.eval .sub (s.reg 232) (word b 1))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 0)))) (s.reg 233) = _
    rw [Z,r2,wSub (by omega) hrz,H.packets,wMul]
    rfl
  · change Bin.eval .sub (Bin.eval .shl (word b 1) (s.reg 234)) (word b 1) = _
    rw [H.lanes]
    exact WMI.Cost.Leaf.Mask.low_eval hb hL

theorem code_saved (e : F ≃ Fin q) (a : Reg) (ha : a.val<156 ∨ 165<a.val) :
    Rows.saves a (code e) = true := by
  have ne (z : Reg) (h : 156≤z.val ∧ z.val≤165) : a≠z := fun hh => by rw [hh] at ha;omega
  have aux (xs : List (Fin q)) :
      Rows.saves a (block (xs.flatMap (plane e))) = true := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      by_cases h : z = e 0 <;>
        simp [plane,h,block,Rows.saves,Rows.silent,ne 163 (by decide),ih]
  simp [code,begin,fill,body,packet,bump,block,Rows.saves,Rows.silent,
    ne 156 (by decide),ne 157 (by decide),ne 158 (by decide),ne 159 (by decide),ne 160 (by decide),
    ne 161 (by decide),ne 162 (by decide),ne 164 (by decide),ne 165 (by decide),aux]

theorem exec (e : F ≃ Fin q) (v : Geometry)
    (H : Header (Boot.layout v q n z h bits) s) (rank : s.mem (word b 0)=word b r)
    (ptr : s.mem (word b ((Boot.layout v q n z h bits).ptr 1))=word b v.tensor)
    (hrz : r*r≤z) (hz : z+1<2^b) (hL : v.lanes≤b) (hb : 0<b)
    (fit : Boot.stack v q n z<2^b) :
    ∃ t, Exec (code e) s (16+(3*q+4)*count v r n z) t ∧
      Frame s t (atStart v q r n) (count v r n z*q) ∧ Header (Boot.layout v q n z h bits) t ∧
      (∀ a : Reg, a.val<156 ∨ 165<a.val → t.reg a=s.reg a) ∧
      ∀ j < count v r n z, ∀ lane : Fin b, lane.val<v.lanes →
        Enc (Image.codec e) t (word b (atStart v q r n+j*q)) lane 0 := by
  have nfit : atStart v q r n+count v r n z*q=Boot.stack v q n z := by
    unfold atStart count Boot.stack
    rw [Nat.mul_assoc (z-r*r),Nat.add_assoc,←Nat.add_mul,show r*r+(z-r*r)=z by omega]
  have cq : 0<q := (Nat.zero_le _).trans_lt (e 0).isLt
  have countFit := (Nat.le_mul_of_pos_right (count v r n z) cq).trans_lt
    (show count v r n z*q<2^b by omega)
  obtain ⟨t,h,F,Z⟩ := fill_exec e (begin_exact v H rank ptr hrz hz hL hb) (by rwa [nfit]) countFit hL
  have run : Exec (code e) s ((begin q).length+bill q (count v r n z)) t :=
    .seq (block_exec (begin q) s) h
  have save (a : Reg) (ha : a.val<156 ∨ 165<a.val) : t.reg a=s.reg a :=
    Rows.saved run a (code_saved e a ha)
  refine ⟨t,?_,F,H.saved run (fun a ha => code_saved e a (.inr (by omega))),save,Z⟩
  rw [show 16+(3*q+4)*count v r n z=(begin q).length+bill q (count v r n z) by simp [begin,bill];omega]
  exact run

theorem extra_bound (v : Geometry) (hrz : r*r≤z) (hzz : z<2*(r*r)) :
    count v r n z ≤ r*r*packets v n := by
  unfold count
  exact Nat.mul_le_mul_right _ (by omega)

end WMI.Cost.ProfileDriver.Zero


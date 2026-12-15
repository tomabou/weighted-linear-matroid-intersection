import WMI.PackedSliceEncoded
import WMI.PivotCrossFinish

/-! # Booting the three physical operands for a crossing product
The static inputs are selector addresses, source packet bases and strides,
not pre-materialized matrix entries. All three local matrices are written
by the compiled program itself.
-/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b q rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms : ℕ}
  {s t : State b}

structure Plan (s : State b) (rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms : ℕ) : Prop where
  rows : s.reg 224=word b rows
  history : s.reg 85=word b k
  packets : s.reg 226=word b p
  lanes : s.reg 227=word b L
  shift : s.reg 228=word b off
  lease : s.reg 230=word b lease
  scratch : s.reg 231=word b scratch
  dest : s.reg 232=word b dst
  scale : s.reg 233=word b up
  left : s.reg 216=word b lp
  leftStride : s.reg 217=word b ls
  right : s.reg 218=word b rp
  rightStride : s.reg 219=word b rs
  base : s.reg 212=word b zp
  baseStride : s.reg 215=word b zs
  rowList : s.reg 223=word b rowList
  termList : s.reg 225=word b terms

abbrev PlanReg (z : Reg) : Prop :=
  z ∈ ([224,85,226,227,228,230,231,232,233,216,217,218,219,212,215,223,225] : List Reg)

theorem Plan.frame (A : Plan s rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (f : ∀ z, PlanReg z → t.reg z=s.reg z) :
    Plan t rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms := by
  constructor
  all_goals
    rw [f _ (by decide)]
    first | exact A.rows | exact A.history | exact A.packets | exact A.lanes | exact A.shift |
      exact A.lease | exact A.scratch | exact A.dest | exact A.scale | exact A.left | exact A.leftStride |
      exact A.right | exact A.rightStride | exact A.base | exact A.baseStride | exact A.rowList | exact A.termList

def leftBoot (q : ℕ) : List Op :=
  [.lit 185 q,.lit 186 1,.mov 199 216,.mov 200 223,.mov 201 225,
   .mov 202 224,.mov 203 85,.mov 204 217,.lit 205 q,.mov 206 230]

def segmentBoot (q : ℕ) : List Op :=
  [.lit 193 q,.lit 186 1,.mov 183 228,.alu .sub 184 227 228,.mov 203 226]

def rightBoot (q : ℕ) : List Op :=
  segmentBoot q ++
  [.mov 199 218,.mov 200 225,.mov 201 219,.mov 202 85,
   .alu .mul 205 224 85,.alu .mul 205 205 193,.alu .add 205 230 205]

def baseBoot (q : ℕ) : List Op :=
  segmentBoot q ++
  [.mov 199 212,.mov 200 223,.mov 201 215,.mov 202 224,.mov 205 232]

def productBoot (q : ℕ) : List Op :=
  [.mov 255 230,.mov 120 233,.lit 124 0,.alu .mul 125 224 85,
   .alu .mul 50 85 226,.alu .add 50 125 50,.mov 127 224,.mov 128 85,.mov 129 226,
   .mov 140 232,.lit 142 q,.alu .mul 142 226 142,.mov 144 224,.mov 145 226,
   .mov 146 231,.lit 147 1]

def leftCmd (q : ℕ) := Cmd.seq (block (leftBoot q)) IndexCopy.rectangle
def rightCmd (q : ℕ) := Cmd.seq (block (rightBoot q)) Slice.gather
def baseCmd (q : ℕ) := Cmd.seq (block (baseBoot q)) Slice.gather

def prepare (q : ℕ) :=
  Cmd.seq (leftCmd q) (.seq (rightCmd q) (.seq (baseCmd q) (block (productBoot q))))

def prepTicks (q rows k p : ℕ) :=
  (10+IndexCopy.rectCost q rows k)+((12+Slice.gatherCost q k p)+
    ((10+Slice.gatherCost q rows p)+16))

theorem left_ready (A : Plan s rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms) :
    IndexCopy.RectArgs (execute (leftBoot q) s) q lp rowList terms ls q lease rows k :=
  ⟨rfl,rfl,A.left,A.rowList,A.termList,A.rows,A.history,A.leftStride,rfl,A.lease⟩

theorem right_ready (A : Plan s rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (hL : L<2^b) (ho : off≤L) :
    Slice.GatherArgs (execute (rightBoot q) s) q rp terms rs (lease+rows*k*q) off L k p := by
  refine ⟨A.right,A.termList,A.rightStride,A.history,A.packets,?_,rfl,rfl,A.shift,?_⟩
  · change Bin.eval .add (s.reg 230)
      (Bin.eval .mul (Bin.eval .mul (s.reg 224) (s.reg 85)) (word b q))=_
    rw [A.lease,A.rows,A.history,wMul,wMul,wAdd]
  · change Bin.eval .sub (s.reg 227) (s.reg 228)=_
    rw [A.lanes,A.shift,wSub hL ho]

theorem base_ready (A : Plan s rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (hL : L<2^b) (ho : off≤L) :
    Slice.GatherArgs (execute (baseBoot q) s) q zp rowList zs dst off L rows p := by
  refine ⟨A.base,A.rowList,A.baseStride,A.rows,A.packets,A.dest,rfl,rfl,A.shift,?_⟩
  change Bin.eval .sub (s.reg 227) (s.reg 228)=_
  rw [A.lanes,A.shift,wSub hL ho]

theorem product_ready (A : Plan s rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms) :
    Call.Args (execute (productBoot q) s) (word b lease) (rows*k+k*p) up 0 (rows*k) rows k p ∧
      PanelKernel.Patch (execute (productBoot q) s) dst scratch rows p (p*q) := by
  refine ⟨⟨A.lease,?_,A.scale,rfl,?_,A.rows,A.history,A.packets⟩,
    ⟨A.dest,?_,A.rows,A.packets,A.scratch,rfl⟩⟩
  · change Bin.eval .add (Bin.eval .mul (s.reg 224) (s.reg 85))
      (Bin.eval .mul (s.reg 85) (s.reg 226))=_
    rw [A.rows,A.history,A.packets,wMul,wMul,wAdd]
  · change Bin.eval .mul (s.reg 224) (s.reg 85)=_
    rw [A.rows,A.history,wMul]
  · change Bin.eval .mul (s.reg 226) (word b q)=_
    rw [A.packets,wMul]

theorem plan_range (z : Reg) (hz : PlanReg z) : z.val=85 ∨ 210<z.val := by
  simp only [PlanReg,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide

theorem left_stable (z : Reg) (hz : PlanReg z) : Rows.saves z (leftCmd q)=true := by
  have hs := IndexCopy.rect_saves z (by have := plan_range z hz;omega)
  rw [leftCmd,Rows.saves,Bool.and_eq_true]
  refine ⟨?_,hs⟩
  simp only [PlanReg,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> rfl

theorem right_stable (z : Reg) (hz : PlanReg z) : Rows.saves z (rightCmd q)=true := by
  have hs := Slice.gather_saves z (by have := plan_range z hz;omega)
  rw [rightCmd,Rows.saves,Bool.and_eq_true]
  refine ⟨?_,hs⟩
  simp only [PlanReg,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> rfl

theorem base_stable (z : Reg) (hz : PlanReg z) : Rows.saves z (baseCmd q)=true := by
  have hs := Slice.gather_saves z (by have := plan_range z hz;omega)
  rw [baseCmd,Rows.saves,Bool.and_eq_true]
  refine ⟨?_,hs⟩
  simp only [PlanReg,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> rfl

end WMI.PivotCache.CrossBlock


import WMI.CostProfileHalving
import WMI.PackedPadRAM
import WMI.TensorInput

/-! Compute the native DFS layout from the already prepared tensor
geometry. Heap tapes and phase cells are reserved arithmetically, not
zero-filled. Only the metadata pointer for the root is written here. -/
namespace WMI.Cost.ProfileDriver.Boot
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.TensorPrune.Input
variable {b q r n h z : ℕ} {s : State b}

def saveGeom : List Op :=
  [.mov 240 234,.mov 241 238,.mov 242 237,.mov 243 235,.alu .mul 120 236 236]

def place (q : ℕ) : List Op :=
  [.mov 221 61,.lit 226 1,.lit 220 1,.lit 223 0,.lit 224 1,.lit 225 0,
   .lit 244 q,.alu .mul 245 241 244,.alu .mul 246 121 245,.alu .add 222 240 246,
   .alu .add 230 222 221,.alu .add 232 121 226,.alu .add 245 121 121,.alu .add 231 230 245,
   .alu .mul 246 245 232,.alu .add 236 231 246,
   .mov 233 241,.mov 234 242,.mov 235 243,
   .alu .add 245 230 226,.store 245 240]

def code (q : ℕ) : Cmd :=
  .seq (block saveGeom) (.seq (PadRAM.code 2) (.seq (block (place q)) Halving.code))

def stack (v : Geometry) (q n z : ℕ) := v.tensor+z*(packets v n*q)

def layout (v : Geometry) (q n z h half : ℕ) : Layout :=
  let a := stack v q n z + h
  let o := a + 2*z
  let slots := z+1
  ⟨a,o,slots,packets v n,v.lanes,n,o+2*z*slots,half⟩

def finish (v : Geometry) (q n z h : ℕ) := (layout v q n z h 0).mask+packets v n

structure Placed (s : State b) (v : Geometry) (q n h z : ℕ) : Prop where
  cursor : Cursor s 1 h (stack v q n z) 0 0
  metadata : s.reg 230 = word b (layout v q n z h 0).metadata
  tapes : s.reg 231 = word b (layout v q n z h 0).tapes
  slots : s.reg 232 = word b (layout v q n z h 0).slots
  packets : s.reg 233 = word b (layout v q n z h 0).packets
  lanes : s.reg 234 = word b v.lanes
  width : s.reg 235 = word b n
  mask : s.reg 236 = word b (layout v q n z h 0).mask

theorem placed (v : Geometry)
    (H : s.reg 61=word b h) (Z : s.reg 121=word b z)
    (T : s.reg 240=word b v.tensor) (P : s.reg 241=word b (packets v n))
    (L : s.reg 242=word b v.lanes) (N : s.reg 243=word b n) :
    let a := execute (place q) s
    Placed a v q n h z ∧
      a.mem=(s.write (word b ((layout v q n z h 0).ptr 1)) (word b v.tensor)).mem := by
  let a := execute (place q) s
  have hStack : a.reg 222 = word b (stack v q n z) := by
    change Bin.eval .add (s.reg 240) (Bin.eval .mul (s.reg 121)
      (Bin.eval .mul (s.reg 241) (word b q))) = _
    rw [T,Z,P,wMul,wMul,wAdd];rfl
  have hMeta : a.reg 230 = word b (layout v q n z h 0).metadata := by
    change Bin.eval .add (a.reg 222) (s.reg 61) = _
    rw [hStack,H,wAdd];rfl
  have hTapes : a.reg 231 = word b (layout v q n z h 0).tapes := by
    change Bin.eval .add (a.reg 230) (Bin.eval .add (s.reg 121) (s.reg 121)) = _
    rw [hMeta,Z,wAdd,wAdd,←Nat.two_mul];rfl
  have hSlots : a.reg 232 = word b (layout v q n z h 0).slots := by
    change Bin.eval .add (s.reg 121) (word b 1) = _
    rw [Z,wAdd];rfl
  have hMask : a.reg 236 = word b (layout v q n z h 0).mask := by
    change Bin.eval .add (a.reg 231) (Bin.eval .mul
      (Bin.eval .add (s.reg 121) (s.reg 121)) (a.reg 232)) = _
    rw [hTapes,Z,hSlots,wAdd,wMul,wAdd,←Nat.two_mul];rfl
  refine ⟨⟨⟨rfl,H,hStack,rfl,rfl,rfl,rfl⟩,hMeta,hTapes,hSlots,P,L,N,hMask⟩,?_⟩
  change (s.write (Bin.eval .add (a.reg 230) (word b 1)) (s.reg 240)).mem = _
  rw [T,hMeta,wAdd]
  rfl

theorem arena (v : Geometry) {j : ℕ} (hF : finish v q n z h<2^b) :
    Arena (layout v q n z h j) b z (2*z) := by
  dsimp [finish,layout] at hF
  refine ⟨le_rfl,?_,?_,le_rfl⟩
  · change stack v q n z+h+2*z<2^b
    omega
  · change stack v q n z+h+2*z+2*z*(z+1)<2^b
    omega

theorem stack_room (v : Geometry) (hw : 1<b) (H : z=2^h) (hF : finish v q n z h<2^b) :
    Room b 1 h (stack v q n z) 0 := by
  unfold finish layout at hF
  dsimp at hF
  exact ⟨by rw [←H];omega,by omega,by omega,by omega,hw⟩

theorem output_reserve {r h : ℕ} (_hr : 0<r) (hz : 2^h<2*(r*r)) :
    2*2^h*(2^h+1) ≤ 8*r^4 := by
  have hm := Nat.mul_le_mul (show 2*2^h≤4*(r*r) by omega) (show 2^h+1≤2*(r*r) by omega)
  calc
    _ ≤ 4*(r*r)*(2*(r*r)) := hm
    _ = _ := by ring

theorem boot_exec (v : Geometry) (ABI : WMI.TensorPrune.Input.ABI s v r n)
    (hr : 0<r) (hw : 1<b)
    (fits : ∀ h, r*r≤2^h → 2^h<2*(r*r) → finish v q n (2^h) h<2^b)
    (hf₂ : 2*(r*r)≤2^b) :
    ∃ t k h l,
      Exec (code q) s k t ∧ k≤41+5*h+7*l ∧ r*r≤2^h ∧ 2^h<2*(r*r) ∧
      2^l<b ∧ b≤2^l*2 ∧
      let g := layout v q n (2^h) h (2^l)
      Cursor t 1 h (stack v q n (2^h)) 0 0 ∧ Header g t ∧ Arena g b (2^h) (2*2^h) ∧
      Room b 1 h (stack v q n (2^h)) 0 ∧
      t.mem (word b (g.ptr 1)) = word b v.tensor ∧
      (∀ a : Word b, a.val≠g.ptr 1 → t.mem a=s.mem a) ∧
      t.reg 132=s.reg 132 := by
  let u := execute saveGeom s
  have hU : u.reg 120 = word b (r*r) := by
    change Bin.eval .mul (s.reg 236) (s.reg 236) = _
    rw [ABI.rank,wMul]
  obtain ⟨h,a,ha,hA,hZ,hG,hmin,haM⟩ := PadRAM.depth_exec (a:=2) (by decide) (Nat.mul_pos hr hr) hU hf₂
  have hold (z : Reg) (hz : 239<z.val) : a.reg z=u.reg z :=
    Rows.saved ha z (PadRAM.saves 2 z ⟨by intro e;rw [e] at hz;omega,
      by intro e;rw [e] at hz;omega,by intro e;rw [e] at hz;omega,
      by intro e;rw [e] at hz;omega,by intro e;rw [e] at hz;omega⟩)
  let c := execute (place q) a
  obtain ⟨C,cm⟩ := placed (q:=q) v hA.depth hA.padded
    ((hold 240 (by decide)).trans ABI.tensor)
    ((hold 241 (by decide)).trans ABI.numPackets)
    ((hold 242 (by decide)).trans ABI.lanes)
    ((hold 243 (by decide)).trans ABI.width)
  obtain ⟨t,j,l,ht,hj,hb,hL,hv,hTM⟩ := Halving.exec hw C.cursor.one
  let g := layout v q n (2^h) h (2^l)
  have keep (z : Reg) (hz : 219<z.val ∧ z.val≠237) : t.reg z=c.reg z :=
    Rows.saved ht z (Halving.saves_reg z (.inr hz))
  have AU : Cursor t 1 h (stack v q n (2^h)) 0 0 :=
    ⟨(keep 220 (by decide)).trans C.cursor.node,(keep 221 (by decide)).trans C.cursor.rank,
     (keep 222 (by decide)).trans C.cursor.top,(keep 223 (by decide)).trans C.cursor.depth,
     (keep 224 (by decide)).trans C.cursor.run,(keep 225 (by decide)).trans C.cursor.mode,
     (keep 226 (by decide)).trans C.cursor.one⟩
  have G : Header g t :=
    ⟨(keep 230 (by decide)).trans C.metadata,(keep 231 (by decide)).trans C.tapes,
     (keep 232 (by decide)).trans C.slots,(keep 233 (by decide)).trans C.packets,
     (keep 234 (by decide)).trans C.lanes,(keep 235 (by decide)).trans C.width,
     (keep 236 (by decide)).trans C.mask,hv⟩
  have hF := fits h hZ hG
  have hAren : Arena g b (2^h) (2*2^h) := arena v hF
  have gFit : g.ptr 1 < 2^b := by
    have := hAren.ptrFit
    have : 0<2^h := Nat.pow_pos (by decide)
    unfold Layout.ptr
    omega
  have tm' : t.mem=(s.write (word b (g.ptr 1)) (word b v.tensor)).mem := by
    rw [hTM,cm]
    have ha' : a.mem=s.mem := haM
    simp only [State.write] at *
    rw [ha']
    rfl
  refine ⟨t,_,h,l,.seq (block_exec saveGeom s) (.seq ha (.seq (block_exec (place q) a) ht)),
    by simp [place,saveGeom];omega,hZ,hG,hb,hL,AU,G,hAren,stack_room v hw rfl hF,?_,?_,?_⟩
  · rw [tm',State.write_eq]
  · intro a ha
    rw [tm',State.write_ne]
    intro e
    exact ha (by rw [e,word_exact gFit])
  · have touch : t.reg 132=c.reg 132 :=
      Rows.saved ht 132 (Halving.saves_reg 132 (.inl (by decide)))
    have no : a.reg 132=u.reg 132 :=
      Rows.saved ha 132 (PadRAM.saves 2 132 (by decide))
    change t.reg 132=s.reg 132
    rw [touch,show c.reg 132=a.reg 132 from rfl,no]
    rfl

end WMI.Cost.ProfileDriver.Boot


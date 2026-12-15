import WMI.CostProfileGroupCompose
import WMI.TensorSchurCoeffBridge
import WMI.TensorSchurGather

/-! Fixed register/arena boot for a native wide tile. The scalar
coefficient slab and the selected row tape remain resident before the
scratch suffix, which is reused at every packet group. -/
namespace WMI.Cost.ProfileDriver.Groups.ABI

open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.TensorPrune WMI.TensorPrune.GatherSetup
open WMI.PivotCache.FieldInit (span)
variable {F : Type} [Field F] {b q w m k cap cols src off : ℕ}
variable {s : State b} {g : Layout}

def suffix (q w m k : ℕ) := SchurCoeffBridge.targetAt q w m k+m*k
def bankAt (q w m k cap : ℕ) := suffix q w m k+cap
def rightAt (q w m k cap : ℕ) := bankAt q w m k cap+(m*k)*q

def setup (q : ℕ) : List Op :=
  [.alu .mul 111 176 163,.alu .add 110 163 163,.alu .add 115 173 110,
   .alu .add 110 111 111,.alu .add 110 110 111,.alu .add 115 115 110,
   .alu .add 115 115 163,.alu .add 115 115 176,
   .lit 110 (2*span q),.alu .add 112 115 176,.alu .add 112 112 110,
   .alu .add 110 163 163,.alu .mul 114 163 110,.alu .add 112 112 114,
   .alu .add 112 112 110,.alu .add 116 112 111,.alu .add 113 116 184,
   .lit 110 q,.alu .mul 114 111 110,.alu .add 114 113 114,.mov 117 114]

def toBroadcast : List Op :=
  [.mov 117 112,.mov 118 113,.mov 119 176,.mov 120 163]

def toMultiply : List Op :=
  [.mov 255 113,.lit 124 0,.mov 125 111,.mov 127 176,.mov 128 163,.mov 129 181,
   .mov 120 176,.alu .mul 50 163 181,.alu .add 50 111 50]

structure Boot (s : State b) (w m k cap : ℕ) : Prop where
  work : s.reg 173=word b w
  height : s.reg 176=word b m
  selected : s.reg 163=word b k
  cap : s.reg 184=word b cap

structure Slots (s : State b) (q w m k cap : ℕ) : Prop where
  area : s.reg 111=word b (m*k)
  scalar : s.reg 112=word b (SchurCoeffBridge.targetAt q w m k)
  bank : s.reg 113=word b (bankAt q w m k cap)
  right : s.reg 114=word b (rightAt q w m k cap)
  rows : s.reg 115=word b (outputAt w m k)
  cols : s.reg 116=word b (suffix q w m k)

theorem setup_exec (A : Boot s w m k cap) :
    let t := execute (setup q) s
    Slots t q w m k cap ∧ t.reg 117=word b (rightAt q w m k cap) ∧ t.mem=s.mem := by
  intro t
  have a : t.reg 111=word b (m*k) := by
    change Bin.eval .mul (s.reg 176) (s.reg 163)=_
    rw [A.height,A.selected,wMul]
  have rt : t.reg 115=word b (outputAt w m k) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 173)
      (Bin.eval .add (s.reg 163) (s.reg 163)))
      (Bin.eval .add (Bin.eval .add (t.reg 111) (t.reg 111)) (t.reg 111))) (s.reg 163))
        (s.reg 176)=_
    rw [A.work,A.height,A.selected,a]
    simp only [wAdd]
    unfold outputAt indexAt pivotAt scratchAt sourceAt
    congr 1
    ring
  have sc : t.reg 112=word b (SchurCoeffBridge.targetAt q w m k) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add (t.reg 115) (s.reg 176))
      (word b (2*span q))) (Bin.eval .mul (s.reg 163) (Bin.eval .add (s.reg 163) (s.reg 163))))
        (Bin.eval .add (s.reg 163) (s.reg 163))=_
    rw [rt,A.height,A.selected]
    simp only [wAdd,wMul,SchurCoeffBridge.targetAt,AugmentBridge.augmentedAt,romAt,Nat.two_mul]
  have ct : t.reg 116=word b (suffix q w m k) := by
    change Bin.eval .add (t.reg 112) (t.reg 111)=_
    rw [sc,a,wAdd];rfl
  have ba : t.reg 113=word b (bankAt q w m k cap) := by
    change Bin.eval .add (t.reg 116) (s.reg 184)=_
    rw [ct,A.cap,wAdd];rfl
  have ra : t.reg 114=word b (rightAt q w m k cap) := by
    change Bin.eval .add (t.reg 113) (Bin.eval .mul (t.reg 111) (word b q))=_
    rw [ba,a,wMul,wAdd];rfl
  exact ⟨⟨a,sc,ba,ra,rt,ct⟩,ra,rfl⟩

theorem gather_args (T : Slots s q w m k cap)
    (hd : s.reg 117=word b (rightAt q w m k cap))
    (hSrc : s.reg 174=word b src) (hk : s.reg 163=word b k)
    (ho : s.reg 180=word b off) (hc : s.reg 181=word b cols)
    (hPitch : s.reg 177=word b (rowWords g q)) :
    SchurGather.Args s src (outputAt w m k) (suffix q w m k) (rightAt q w m k cap)
      k off cols (rowWords g q) :=
  ⟨hSrc,T.rows,T.cols,hd,hk,ho,hc,hPitch⟩

theorem broadcast_args (T : Slots s q w m k cap)
    (hm : s.reg 176=word b m) (hk : s.reg 163=word b k) :
    let t := execute toBroadcast s
    t.reg 117=word b (SchurCoeffBridge.targetAt q w m k) ∧
    t.reg 118=word b (bankAt q w m k cap) ∧
    t.reg 119=word b m ∧ t.reg 120=word b k ∧ t.mem=s.mem :=
  ⟨T.scalar,T.bank,hm,hk,rfl⟩

theorem multiply_args (T : Slots s q w m k cap)
    (hm : s.reg 176=word b m) (hk : s.reg 163=word b k)
    (hc : s.reg 181=word b cols) :
    let t := execute toMultiply s
    Call.Args t (word b (bankAt q w m k cap)) (m*k+k*cols) m 0 (m*k) m k cols ∧
      t.mem=s.mem := by
  refine ⟨⟨T.bank,?_,hm,rfl,T.area,hm,hk,hc⟩,rfl⟩
  change Bin.eval .add (s.reg 111) (Bin.eval .mul (s.reg 163) (s.reg 181))=_
  rw [T.area,hk,hc,wMul,wAdd]

theorem setup_saves (q : ℕ) (a : Reg) (h : a.val<110 ∨ 117<a.val) :
    Rows.saves a (block (setup q))=true := by
  have ne (x : Reg) (hx : 110≤x.val∧x.val≤117) : a≠x := by intro H; rw [H] at h;omega
  simp [setup,block,Rows.saves,Rows.silent,ne 110 (by decide),ne 111 (by decide),
    ne 112 (by decide),ne 113 (by decide),ne 114 (by decide),ne 115 (by decide),
    ne 116 (by decide),ne 117 (by decide)]

theorem broadcast_saves (a : Reg) (h : a.val<117 ∨ 120<a.val) :
    Rows.saves a (block toBroadcast)=true := by
  have ne (x : Reg) (hx : 117≤x.val∧x.val≤120) : a≠x := by intro H; rw [H] at h;omega
  simp [toBroadcast,block,Rows.saves,Rows.silent,
    ne 117 (by decide),ne 118 (by decide),ne 119 (by decide),ne 120 (by decide)]

theorem multiply_saves (a : Reg) (h : 130≤a.val) (hn : a≠255) :
    Rows.saves a (block toMultiply)=true := by
  have ne (x : Reg) (hx : x.val<130) : a≠x := by intro H; rw [H] at h;omega
  simp [toMultiply,block,Rows.saves,Rows.silent,hn,
    ne 50 (by decide),ne 120 (by decide),ne 124 (by decide),ne 125 (by decide),
    ne 127 (by decide),ne 128 (by decide),ne 129 (by decide)]

theorem Slots.saved {t : State b} (T : Slots s q w m k cap)
    (H : ∀ z : Reg, 111≤z.val → z.val≤116 → t.reg z=s.reg z) :
    Slots t q w m k cap :=
  ⟨(H 111 (by decide) (by decide)).trans T.area,(H 112 (by decide) (by decide)).trans T.scalar,
   (H 113 (by decide) (by decide)).trans T.bank,(H 114 (by decide) (by decide)).trans T.right,
   (H 115 (by decide) (by decide)).trans T.rows,(H 116 (by decide) (by decide)).trans T.cols⟩

end WMI.Cost.ProfileDriver.Groups.ABI


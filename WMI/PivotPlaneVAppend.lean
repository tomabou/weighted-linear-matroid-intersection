import WMI.PivotPlaneVRow
import WMI.PackedTail
import WMI.PivotFlushBoot

/-!
# Actual packed append of the corrected pivot row
The fresh V row is computed using the current dictionary (old active
count), written packetwise and explicitly zero-padded in its last packet.
This component never repacks the live scalar columns. The active count
is not incremented here: the U side must finish before factor activation.
-/
namespace WMI.PivotCache.PlaneVAppend
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneFlush
open WMI.PivotCache.FlushBoot

variable {F : Type} [Field F] {b q r n L : ℕ}
variable {s : State b} (enc : F ≃ Fin q) (C : Cache F r n) (G : Geometry b)

def lastStart (n L : ℕ) := (Rows.parts n L-1)*L
def lastValid (n L : ℕ) := n-lastStart n L

theorem last_bounds (hn : 0 < n) (hL : 0 < L) :
    lastStart n L < n ∧ n ≤ lastStart n L+L := by
  have hp : 0 < Rows.parts n L := by rw [Rows.parts_step hn hL]; omega
  have hx : Rows.parts n L*L = lastStart n L+L := by
    unfold lastStart
    have he : Rows.parts n L = (Rows.parts n L-1)+1 := by omega
    calc
      _ = ((Rows.parts n L-1)+1)*L := congrArg (·*L) he
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  have he := Nat.div_add_mod (n+L-1) L
  change L*Rows.parts n L+(n+L-1)%L = n+L-1 at he
  rw [Nat.mul_comm L,hx] at he
  have hh := Nat.mod_lt (n+L-1) hL
  omega

def head (q : ℕ) : List Op :=
  [.alu .mul 175 103 215,.alu .add 175 212 175,.alu .mul 176 103 217,.alu .add 176 216 176,
   .mov 177 218,.alu .mul 180 85 219,.alu .add 180 218 180,
   .mov 181 214,.lit 183 q,.alu .add 182 214 183,.mov 186 219,.mov 189 85,.mov 191 222,.lit 188 1]

def prepareTail (q : ℕ) : List Op :=
  [.lit 253 1,.alu .sub 240 222 253,.alu .mul 240 240 252,.alu .sub 240 251 240,
    .mov 241 252,.lit 253 q,.alu .sub 239 180 253]

def code : Cmd :=
  .seq (block (head q)) (.seq (PlaneVRow.code enc) (.seq (block (prepareTail q)) (Tail.code enc)))

def cost (q k P : ℕ) := 30+6*q+PlaneVRow.ticks q k P

def dst : ℕ := G.pR+C.history.length*G.sR

structure MoreRoom (C : Cache F r n) (G : Geometry b) (q : ℕ) : Prop where
  uBeforeV : G.pL+r*G.sL ≤ G.pR
  vBeforeBase : G.pR+(C.history.length+1)*G.sR ≤ G.addr
  extraScratch : G.scratch+2*q ≤ G.offset.val
  nFit : n < 2^b
  kFit : C.history.length < 2^b
  qFit : q < 2^b

def Row (t : State b) (i : Fin r) (L : ℕ) : Prop :=
  ∀ (p : Fin (Rows.parts n L)) (lane : Fin b), lane.val<L →
    Enc (Image.codec enc) t (word b (dst C G+p.val*q)) lane
      (if h : p.val*L+lane.val<n then C.eval i ⟨_,h⟩ else 0)

private theorem col (p : ℕ) (i : Fin b) (hl : i.val<L) (hL : 0<L) :
    (p*L+i.val)/L=p ∧ (p*L+i.val)%L=i.val := by
  rw [Nat.mul_comm p L,Nat.mul_add_div hL,Nat.div_eq_of_lt hl,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hl]
  exact ⟨rfl,rfl⟩

theorem appendV_exec (hL : 0<L) (hb : L≤b) (H : Resident enc C s hL hb G)
    (M : MoreRoom C G q) (i : Fin r) (hn : 0 < n)
    (hp : s.reg 103 = word b i.val) (hnReg : s.reg 251 = word b n)
    (hLReg : s.reg 252 = word b L) :
    ∃ t, Exec (code enc) s (cost q C.history.length (Rows.parts n L)) t ∧
      PlaneVRow.Frame s t (dst C G) G.scratch (G.scratch+q) (Rows.parts n L) q ∧
      Row enc C G t i L := by
  let p := Rows.parts n L
  let k := C.history.length
  let base := G.addr+i.val*G.ds
  let ul := G.pL+i.val*G.sL
  let acc := dst C G
  have hp' : 0 < p := by unfold p; rw [Rows.parts_step hn hL]; omega
  have hpfit : p < 2^b := (Rows.parts_le hL).trans_lt M.nFit
  have hR := H.room
  have hdr := hR.dstFit; have hs := hR.scratchFit; have hrw := hR.rightStride; have hdw := hR.dstStride
  have hlt := hR.leftStride; have hue := M.uBeforeV; have hvr := M.vBeforeBase; have hof := G.offset.isLt
  change G.pR+(k+1)*G.sR ≤ G.addr at hvr
  rw [Nat.succ_mul] at hvr
  change p*q≤G.sR at hrw
  change p*q≤G.ds at hdw
  change k*q≤G.sL at hlt
  have hiL := Nat.mul_le_mul_right G.sL (Nat.succ_le_of_lt i.isLt)
  have hiD := Nat.mul_le_mul_right G.ds (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hiL hiD
  have hAcc : acc = G.pR+k*G.sR := rfl
  have hq := Nat.mul_le_mul_right q (show 1≤p by omega)
  rw [Nat.one_mul] at hq
  have hroom : PlaneVRow.Room b q base ul G.pR acc G.scratch (G.scratch+q) k G.sR p := by
    unfold base ul
    exact ⟨M.qFit,M.kFit,hpfit,hrw,by omega,hAcc,by omega,by omega,by omega,by omega,by have := M.extraScratch; omega,
      Or.inr (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),
      Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (Nat.le_refl _)⟩
  let u := execute (head q) s
  have H' := H.anchors
  have hReady : PlaneVRow.Ready u base ul G.pR acc G.scratch (G.scratch+q) k G.sR p :=
    ⟨⟨by
      change Bin.eval .add (s.reg 212) (Bin.eval .mul (s.reg 103) (s.reg 215)) = _
      rw [H'.dest,hp,H'.dst_stride,wMul,wAdd],by
      change Bin.eval .add (s.reg 216) (Bin.eval .mul (s.reg 103) (s.reg 217)) = _
      rw [H'.left,hp,H'.left_stride,wMul,wAdd],H'.right,by
      change Bin.eval .add (s.reg 218) (Bin.eval .mul (s.reg 85) (s.reg 219)) = _
      rw [H'.right,H.active,H'.right_stride,wMul,wAdd]
      rfl,H'.scratch,by
      change Bin.eval .add (s.reg 214) (word b q) = _
      rw [H'.scratch,wAdd],H'.right_stride,H.active,rfl⟩,H'.count⟩
  obtain ⟨v,he,hframe,hdst,hdata⟩ := PlaneVRow.row_exec enc hReady hroom
  have same (z : Reg) (hz : 223 ≤ z.val ∨ z.val = 222) : v.reg z = u.reg z :=
    Rows.saved he z (PlaneVRow.saves enc z (by omega)
      (by intro eq; rw [eq] at hz; omega) (by intro eq; rw [eq] at hz; omega)
      (by intro eq; rw [eq] at hz; omega) (by intro eq; rw [eq] at hz; omega)
      (by intro eq; rw [eq] at hz; omega) (by intro eq; rw [eq] at hz; omega)
      (by intro eq; rw [eq] at hz; omega) (by intro eq; rw [eq] at hz; omega))
  let w := execute (prepareTail q) v
  let last := acc+(p-1)*q
  obtain ⟨hbelow,hAbove⟩ := last_bounds hn hL
  have hTail : Tail.Input w last (lastValid n L) L := ⟨by
    change Bin.eval .sub (v.reg 180) (word b q) = _
    rw [hdst,wSub (by omega) (by omega)]
    have hh : p*q=(p-1)*q+q := by
      rw [show p=(p-1)+1 by omega,Nat.add_mul,Nat.one_mul]
      rw [show p-1+1-1=p-1 by omega]
    rw [hh]
    congr 1
    unfold last
    omega,by
    change Bin.eval .sub (v.reg 251)
      (Bin.eval .mul (Bin.eval .sub (v.reg 222) (word b 1)) (v.reg 252)) = _
    rw [(same 251 (by decide)).trans hnReg,(same 252 (by decide)).trans hLReg,
      (same 222 (by decide)).trans H'.count,wSub hpfit (by omega),wMul,
      wSub M.nFit (by exact hbelow.le)]
    rfl,(same 252 (by decide)).trans hLReg⟩
  have htFit : last+q ≤ 2^b := by
    have hEq : (p-1)*q+q=p*q := calc
      _ = ((p-1)+1)*q := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [show (p-1)+1=p by omega]
    unfold last
    rw [Nat.add_assoc,hEq]
    exact hroom.destFit
  obtain ⟨t,ht,htFrame,htLive,htZero⟩ := Tail.exec enc hTail (by unfold lastValid; omega) hb hL htFit
  have hex : Exec (code enc) s (cost q k p) t := by
    rw [show cost q k p=(head q).length+(PlaneVRow.ticks q k p+((prepareTail q).length+(9+6*q))) by
      simp [cost,head,prepareTail]; omega]
    exact .seq (block_exec _ _) (.seq he (.seq (block_exec _ _) ht))
  have hLastEnd : last+q=acc+p*q := by
    unfold last
    rw [Nat.add_assoc,← Nat.succ_mul]
    rw [show Nat.succ (p-1)=p by omega]
  refine ⟨t,hex,?_,?_⟩
  · intro a hA hM hD
    have hA' : a.val < acc ∨ acc+p*q ≤ a.val := hA
    have hf : a.val < last ∨ last+q ≤ a.val := by
      rw [hLastEnd]
      unfold last
      omega
    exact (htFrame a hf).trans (hframe a hA hM hD)
  · intro bidx lane hLane
    let j := bidx.val
    have hj : j<p := bidx.isLt
    let colPos := j*L+lane.val
    by_cases hx : colPos<n
    · let label : Fin n := ⟨colPos,hx⟩
      obtain ⟨hPacket,hLane'⟩ := col j lane hLane hL
      let x (a : ℕ) := if ha : a<k then C.left i ⟨a,ha⟩ else 0
      let y (a : ℕ) := if ha : a<k then C.right ⟨a,ha⟩ label else 0
      have hx' (a : ℕ) (ha : a<k) : Enc (Image.codec enc) u (word b (ul+a*q)) lane (x a) := by
        have he := H.factors.left i ⟨a,ha⟩ lane hLane
        unfold x
        rw [dite_eq_left ha]
        exact he
      have hy' (a : ℕ) (ha : a<k) : Enc (Image.codec enc) u (word b (G.pR+a*G.sR+j*q)) lane (y a) := by
        have he := H.factors.right ⟨a,ha⟩ bidx lane hLane
        unfold y
        rw [dite_eq_left ha]
        change Enc (Image.codec enc) s (word b (G.pR+a*G.sR+j*q)) lane _
        simpa [Gather.rightOperand,Gather.packetIndex,colPos,j,hx,label] using he
      have hOld := H.base i label
      have hz' : Enc (Image.codec enc) u (word b (base+j*q)) lane (C.base i label) := by
        rw [ite_eq_right (Nat.not_lt_zero _)] at hOld
        unfold PlaneFlush.lane at hOld
        change label.val/L=j at hPacket
        change label.val%L=lane.val at hLane'
        rwa [hPacket,show (⟨label.val%L,_⟩ : Fin b)=lane from Fin.ext hLane'] at hOld
      have hp' := hdata j hj lane x y (C.base i label) hx' hy' hz'
      have correct : PlaneDot.fold x y (C.base i label) k = C.eval i label := by
        rw [PlaneDot.fold_eq,C.product,Matrix.add_apply,Matrix.mul_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        simp only [x,y,dite_eq_left a.isLt,Fin.eta]
      rw [correct] at hp'
      change Enc (Image.codec enc) t (word b (acc+j*q)) lane
        (if h : colPos<n then C.eval i ⟨colPos,h⟩ else 0)
      rw [dite_eq_left hx]
      by_cases he : j=p-1
      · rw [he] at hp' ⊢
        exact htLive lane (by
          change lane.val < n-(p-1)*L
          change j*L+lane.val<n at hx
          rw [he] at hx
          omega) _ hp'
      · have hh := Nat.mul_le_mul_right q (show j+1≤p-1 by omega)
        rw [Nat.succ_mul] at hh
        exact PlaneTerm.enc_keep enc (by omega) (fun a _ ha => htFrame a (Or.inl (by unfold last; omega))) hp'
    · have he : j=p-1 := by
        by_contra hc
        have hh := Nat.mul_le_mul_right L (show j+1≤p-1 by omega)
        rw [Nat.succ_mul] at hh
        unfold lastStart at hbelow
        change (p-1)*L<n at hbelow
        unfold colPos at hx
        omega
      change Enc (Image.codec enc) t (word b (acc+j*q)) lane
        (if h : colPos<n then C.eval i ⟨colPos,h⟩ else 0)
      rw [dite_eq_right hx,he]
      exact htZero lane (by
        change n-(p-1)*L ≤ lane.val
        change ¬j*L+lane.val<n at hx
        rw [he] at hx
        omega) hLane

end WMI.PivotCache.PlaneVAppend


import WMI.PivotCrossReverseKeep
import WMI.PivotMappedMove
import WMI.PivotBankPivot

/-! # A mapped primal pivot followed by a charged transposed-U append
The transpose argument block is immediately after the protected 16-word
crossing spill. A pivot never receives the new U row as advice.
-/
namespace WMI.PivotCache.ReverseMove
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n L raw spill scan ubase bbase fwd inv mapBase : ℕ}
  {s t : State b} {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b}
  {C : Cache F r (r+n)} {i : Fin r} {j : Fin n}
  {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r}
  {P : Fin (r+n) ≃ Fin (r+n)}

structure Header (s : State b) (base raw scan ubase rank q L : ℕ) : Prop where
  rawWord : s.mem (word b (base+16))=word b raw
  scanWord : s.mem (word b (base+17))=word b scan
  uWord : s.mem (word b (base+18))=word b ubase
  strideWord : s.mem (word b (base+19))=word b (Rows.stride rank q L)
  rankWord : s.mem (word b (base+20))=word b rank
  laneWord : s.mem (word b (base+21))=word b L

theorem Header.keep (H : Header s spill raw scan ubase r q L)
    (fr : ∀ a : Word b, spill+16≤a.val → a.val<spill+22 → t.mem a=s.mem a)
    (fit : spill+22≤2^b) : Header t spill raw scan ubase r q L := by
  have restore (k : ℕ) (h₁ : 16≤k) (h₂ : k<22) :
      t.mem (word b (spill+k))=s.mem (word b (spill+k)) := by
    have addr := word_exact (b:=b) (show spill+k<2^b by omega)
    exact fr _ (by rw [addr]; omega) (by rw [addr]; omega)
  exact ⟨(restore 16 (by decide) (by decide)).trans H.rawWord,
    (restore 17 (by decide) (by decide)).trans H.scanWord,
    (restore 18 (by decide) (by decide)).trans H.uWord,
    (restore 19 (by decide) (by decide)).trans H.strideWord,
    (restore 20 (by decide) (by decide)).trans H.rankWord,
    (restore 21 (by decide) (by decide)).trans H.laneWord⟩

def fields : List Reg := [244,245,246,247,248,249]
def initMeta : List Op :=
  [.mov 242 89,.mov 243 90,.lit 89 1,.lit 90 16,.alu .add 90 211 90]
def doneMeta : List Op := [.mov 89 242,.mov 90 243]
def headerCode : Cmd := Cmd.seq (block initMeta) (.seq (block (Bank.dump fields)) (block doneMeta))

theorem store_header {k : ℕ}
    (args : ReverseU.Args s raw scan ubase r L k q)
    (ptr : s.reg 211=word b spill) (fit : spill+22≤2^b) :
    ∃ t, Exec headerCode s 19 t ∧ Header t spill raw scan ubase r q L ∧
      Load.Outside s t (spill+16) 6 ∧ t.reg 89=s.reg 89 ∧ t.reg 90=s.reg 90 := by
  let v := execute initMeta s
  have atV : Bank.At v (spill+16) := by
    refine ⟨rfl,?_⟩
    change Bin.eval .add (s.reg 211) (word b 16)=_
    rw [ptr,wAdd]
  have fieldsKeep (a : Reg) (h : a∈fields) : v.reg a=s.reg a := by
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h <;> subst a <;> rfl
  obtain ⟨arch,fr⟩ := Bank.dump_exec fields (by unfold fields Bank.Safe;decide) atV
    (by change spill+16+6≤2^b;omega) fieldsKeep
  let w := execute (Bank.dump fields) v
  let t := execute doneMeta w
  have h :
      w.mem (word b (spill+16))=s.reg 244 ∧
      w.mem (word b (spill+17))=s.reg 245 ∧
      w.mem (word b (spill+18))=s.reg 246 ∧
      w.mem (word b (spill+19))=s.reg 247 ∧
      w.mem (word b (spill+20))=s.reg 248 ∧
      w.mem (word b (spill+21))=s.reg 249 ∧ True := arch
  have hh : Header t spill raw scan ubase r q L :=
    ⟨h.1.trans args.raw,h.2.1.trans args.temp,h.2.2.1.trans args.dst,
      h.2.2.2.1.trans args.stride,h.2.2.2.2.1.trans args.rank,h.2.2.2.2.2.1.trans args.lanes⟩
  have r1 : t.reg 89 = s.reg 89 := by
    change w.reg 242=s.reg 89
    rw [Rows.saved (block_exec (Bank.dump fields) v) _ (by decide)]
    rfl
  have r2 : t.reg 90 = s.reg 90 := by
    change w.reg 243=s.reg 90
    rw [Rows.saved (block_exec (Bank.dump fields) v) _ (by decide)]
    rfl
  exact ⟨t,.seq (block_exec _ _) (.seq (block_exec _ _) (block_exec _ _)),hh,
    fun a ha => fr a ha,r1,r2⟩

def activate : List Op :=
  [.lit 150 16,.lit 151 1,.alu .add 150 211 150,
    .load 244 150,.alu .add 150 150 151,.load 245 150,
    .alu .add 150 150 151,.load 246 150,.alu .add 150 150 151,.load 247 150,
    .alu .add 150 150 151,.load 248 150,.alu .add 150 150 151,.load 249 150]

def code (e : F ≃ Fin q) :=
  Cmd.seq (MappedMove.code e) (.seq (block activate) (ReverseU.code q))

theorem activate_ready {k : ℕ} (H : Header s spill raw scan ubase r q L)
    (ptr : s.reg 211=word b spill) (count : s.reg 85=word b (k+1)) :
    ReverseU.Args (execute activate s) raw scan ubase r L k q := by
  have start : Bin.eval .add (s.reg 211) (word b 16)=word b (spill+16) := by rw [ptr,wAdd]
  have next (i : ℕ) : Bin.eval .add (word b (spill+i)) (word b 1)=word b (spill+(i+1)) := by
    rw [wAdd,Nat.add_assoc]
  refine ⟨?_,?_,?_,?_,?_,?_,count⟩
  · change s.mem (Bin.eval .add (s.reg 211) (word b 16))=_
    rw [start,H.rawWord]
  · change s.mem (Bin.eval .add (Bin.eval .add (s.reg 211) (word b 16)) (word b 1))=_
    rw [start,next,H.scanWord]
  · change s.mem (Bin.eval .add (Bin.eval .add (Bin.eval .add (s.reg 211) (word b 16))
      (word b 1)) (word b 1))=_
    rw [start,next,next,H.uWord]
  · change s.mem (Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add
        (s.reg 211) (word b 16)) (word b 1)) (word b 1)) (word b 1))=_
    rw [start,next,next,next,H.strideWord]
  · change s.mem (Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add
        (s.reg 211) (word b 16)) (word b 1)) (word b 1)) (word b 1)) (word b 1))=_
    rw [start,next,next,next,next,H.rankWord]
  · change s.mem (Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add (Bin.eval .add
      (Bin.eval .add (s.reg 211) (word b 16)) (word b 1)) (word b 1)) (word b 1)) (word b 1)) (word b 1))=_
    rw [start,next,next,next,next,next,H.laneWord]

theorem activate_saves (a : Reg) (h : a≠150) (h' : a≠151) (w : a.val<244 ∨ 249<a.val) :
    Rows.saves a (block activate)=true := by
  have ne (z : Reg) (hz : 244≤z.val ∧ z.val≤249) : a≠z := by intro eq;subst z;omega
  simp [activate,block,Rows.saves,Rows.silent,h,h',ne 244 (by decide),ne 245 (by decide),
    ne 246 (by decide),ne 247 (by decide),ne 248 (by decide),ne 249 (by decide)]

theorem pointer_saved (e : F ≃ Fin q) : Rows.saves 211 (MappedMove.code e)=true := by
  have pv : Rows.saves 211 (PlaneVAppend.code e)=true :=
    PlaneVRefine.saves e _ (by unfold PlaneVRefine.Preserved;decide)
  have pl : Rows.saves 211 Locate.code=true := Locate.saves _ (by decide)
  have pu : Rows.saves 211 (UCall.code e)=true := UCall.saves e _ (by decide)
  simp [MappedMove.code,PackedPrep.code,MappedMove.translate,MappedMove.reread,Position.code,
    URefine.commit,URefine.code,URefine.before,URefine.after,URefine.advance,
    Move.select,Labels.exchange,block,Rows.saves,Rows.silent,pv,pl,pu]

omit [Field F] in
theorem u_keep {n' : ℕ} {D : Cache F r n'} (I : ReverseU.Image e D s ubase L hL hb)
    (fit : ubase+D.history.length*Rows.stride r q L≤2^b)
    (fr : ∀ a : Word b, ubase≤a.val → a.val<ubase+D.history.length*Rows.stride r q L →
      t.mem a=s.mem a) : ReverseU.Image e D t ubase L hL hb := by
  intro k i
  have hq : 0<q := (Nat.zero_le (e (D.left i k)).val).trans_lt (e (D.left i k)).isLt
  have col := Rows.bit_address i.isLt (Nat.sub_lt hq (by decide : 0<1)) hL
  have row := Nat.mul_le_mul_right (Rows.stride r q L) (Nat.succ_le_of_lt k.isLt)
  rw [Nat.succ_mul] at row
  apply PlaneTerm.enc_keep e (by omega) ?_ (I k i)
  intro a hlo hhi
  exact fr a (by omega) (by omega)

theorem exec (H : Mirror.Ready e (CrossBlock.permute P C) s hL hb raw)
    (hk : C.history.length<Cost.blockSize r) (A : Labels.Args s fwd inv i j)
    (I : Labels.Image s fwd inv z.labels)
    (M : Position.Image s mapBase P) (ptr : s.reg 99=word b mapBase)
    (lo : inv+(r+n)≤mapBase) (hi : mapBase+(r+n)≤raw)
    (cols : s.reg 251=word b (r+n)) (lanes : s.reg 252=word b L)
    (eval : C.eval=z.A) (arg : Header s spill raw scan ubase r q L)
    (argPtr : s.reg 211=word b spill)
    (argBand : spill+22≤fwd ∨ inv+(r+n)≤spill ∧ spill+22≤raw)
    (R : ReverseU.Room b q r L raw scan ubase C.history.length)
    (sep : Start.offset (Mirror.head raw r) q r (r+n) L≤scan)
    (baseHigh : ubase+(C.history.length+1)*Rows.stride r q L≤bbase)
    (baseFit : bbase+(r+n)*Rows.stride r q L≤2^b)
    (U : ReverseU.Image e (CrossBlock.permute P C) s ubase L hL hb)
    (B : CrossBlock.BaseTranspose e (CrossBlock.permute P C) s bbase L hL hb) :
    ∃ t, Exec (code e) s (MappedMove.ticks q r C.history.length (r+n) L
        (z.free j).val (P.symm (z.free j)).val+(14+ReverseU.ticks q r L)) t ∧
      Mirror.Ready e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) t hL hb raw ∧
      ReverseU.Image e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) t ubase L hL hb ∧
      CrossBlock.BaseTranspose e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) t bbase L hL hb ∧
      Labels.Image t fwd inv (z.swap i j).labels ∧ Position.Image t mapBase P ∧
      (C.push (C.prepare i (z.free j))).eval=(z.swap i j).A ∧
      (C.push (C.prepare i (z.free j))).history.length≤Cost.blockSize r ∧
      Header t spill raw scan ubase r q L ∧ t.reg 211=word b spill ∧
      Bank.Controls s t ∧ t.reg 251=word b (r+n) ∧ t.reg 252=word b L ∧
      (∀ a : Word b, (a.val<fwd ∨ inv+(r+n)≤a.val) →
        (a.val<raw ∨ Start.offset (Mirror.head raw r) q r (r+n) L≤a.val) →
        (a.val<scan ∨ scan+r≤a.val) →
        (a.val<ubase+C.history.length*Rows.stride r q L ∨
          ubase+(C.history.length+1)*Rows.stride r q L≤a.val) → t.mem a=s.mem a) := by
  let D := CrossBlock.permute P C
  let o := D.prepare i (P.symm (z.free j))
  have len : D.history.length=C.history.length := CrossBlock.permute_length P C
  have same : D.push o=CrossBlock.permute P (C.push (C.prepare i (z.free j))) := by
    simpa [D,o] using (CrossBlock.permute_pivot P C i (P.symm (z.free j))).symm
  obtain ⟨v,run,live,labels,mp,ok,cap,fr,regPrimal⟩ :=
    MappedMove.exec H hk A I M ptr lo hi cols lanes eval
  let w := execute activate v
  have we : Exec (block activate) v 14 w := block_exec _ _
  have wMem : w.mem=v.mem := rfl
  have wHeld (a : Word b) (h : a.val<fwd ∨ inv+(r+n)≤a.val)
      (h' : a.val<raw ∨ Start.offset (Mirror.head raw r) q r (r+n) L≤a.val) :
      w.mem a=s.mem a := (congrFun wMem a).trans (fr a h h')
  have labelBefore : inv+(r+n)≤raw := lo.trans (by omega)
  have startBefore : fwd≤raw := (Nat.le_add_right _ _).trans
    (I.bound.lo.trans ((Nat.le_add_right _ _).trans labelBefore))
  have rawFit : raw≤2^b := by have := R.space; have := R.order; have := R.endFit; omega
  have argLow : spill+22≤raw := argBand.elim (fun a => a.trans startBefore) And.right
  have argFit := argLow.trans rawFit
  have arg' : Header v spill raw scan ubase r q L := arg.keep
    (fun a al ha => fr a (argBand.elim (fun h => Or.inl (ha.trans_le h))
      (fun h => Or.inr (h.1.trans (by omega)))) (Or.inl (ha.trans_le argLow))) argFit
  have ptrV : v.reg 211=word b spill := (Rows.saved run 211 (pointer_saved e)).trans argPtr
  have mArgs : ReverseU.Args w raw scan ubase r L D.history.length q := by
    refine activate_ready arg' ptrV ?_
    have vv := live.packed.active
    rwa [← same,show (D.push o).history.length=D.history.length+1 by simp [Cache.push]] at vv
  have mirrorV : Mirror.Ready e (D.push o) v hL hb raw := same.symm ▸ live
  have mirrorW : Mirror.Ready e (D.push o) w hL hb raw := by
    apply MirrorFrame.keepCap mirrorV (by simp [Cache.push,len];have := R.slot;omega)
      (fun a _ => congrFun wMem a)
    · apply PackedPrep.anchor_eq mirrorV.packed.anchors
      intro a h
      unfold PackedPrep.geomReg at h
      exact Rows.saved we a (activate_saves a (by rintro rfl;omega)
        (by rintro rfl;omega) (by omega))
    · exact (Rows.saved we 85 (activate_saves _ (by decide) (by decide) (by decide))).trans mirrorV.packed.active
  have uFrame (a : Word b) (ha : scan≤a.val) : w.mem a=s.mem a :=
    wHeld a (Or.inr (by have := R.space; omega)) (Or.inr (sep.trans ha))
  have U' : ReverseU.Image e D w ubase L hL hb := by
    apply u_keep U _ (fun a lo _ => uFrame a (by have := R.order;omega))
    have h := R.endFit
    rw [CrossBlock.permute_length]
    rw [Nat.succ_mul] at h
    omega
  have B' : CrossBlock.BaseTranspose e D w bbase L hL hb :=
    CrossBlock.BaseTranspose.keep B baseFit (fun a lo _ => uFrame a (by have := R.order;omega))
  have room : ReverseU.Room b q r L raw scan ubase D.history.length := by simpa only [len] using R
  have high : ubase+(D.history.length+1)*Rows.stride r q L≤bbase := by simpa only [len] using baseHigh
  obtain ⟨t,upd,T,U'',B'',outside⟩ :=
    CrossBlock.reverseUpkeep o mirrorW mArgs room sep high baseFit U' B'
  have keepLow (a : Word b) (ha : a.val<raw) : t.mem a=v.mem a := by
    rw [outside a (Or.inl (by have := R.space;omega))
      (Or.inl (by have := R.space; have := R.order;omega))]
    exact congrFun wMem a
  have preserve : Header t spill raw scan ubase r q L := arg'.keep (fun a _ ha =>
    keepLow a (ha.trans_le argLow))
    argFit
  have keepPtr : t.reg 211=word b spill :=
    (Rows.saved upd _ (ReverseU.saves q _ (by decide) (by decide))).trans
      ((Rows.saved we _ (activate_saves _ (by decide) (by decide) (by decide))).trans ptrV)
  have ctrl (a : Reg) (ha : Bank.Control a) : t.reg a=v.reg a := by
    have ha' : 100≤a.val ∧ a.val<150 ∨ 159<a.val ∧ a.val<180 := by
      simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with h|h|h|h|h|h|h|h|h|h|h <;> subst a <;> decide
    have hn₁ : a≠150 := by intro eq;subst a;omega
    have hn₂ : a≠151 := by intro eq;subst a;omega
    exact (Rows.saved upd _ (ReverseU.saves q _ (by omega) (by omega))).trans
      (Rows.saved we _ (activate_saves _ hn₁ hn₂ (by omega)))
  have C251 := regPrimal 251 (by unfold PackedPrep.Keep PackedPrep.geomReg;decide)
    (by decide) (by decide) (by decide) (by decide)
  have C252 := regPrimal 252 (by unfold PackedPrep.Keep PackedPrep.geomReg;decide)
    (by decide) (by decide) (by decide) (by decide)
  have word251 : t.reg 251=word b (r+n) := (Rows.saved upd _ (ReverseU.saves q _ (by decide) (by decide))).trans
    ((Rows.saved we _ (activate_saves _ (by decide) (by decide) (by decide))).trans (C251.trans cols))
  have word252 : t.reg 252=word b L := (Rows.saved upd _ (ReverseU.saves q _ (by decide) (by decide))).trans
    ((Rows.saved we _ (activate_saves _ (by decide) (by decide) (by decide))).trans (C252.trans lanes))
  refine ⟨t,.seq run (.seq we upd),same ▸ T,same ▸ U'',same ▸ B'',
    PackedPrep.labels_keep labels labelBefore keepLow,
    mp.frame (fun a _ h => keepLow a (h.trans_le hi)),ok,cap,preserve,keepPtr,
    (fun a ha => (ctrl a ha).trans (Bank.controls_pivot regPrimal a ha)),word251,word252,?_⟩
  intro a h₁ h₂ h₃ h₄
  have hx : a.val<ubase+D.history.length*Rows.stride r q L ∨
      ubase+(D.history.length+1)*Rows.stride r q L≤a.val := by simpa only [len] using h₄
  exact (outside a h₃ hx).trans (wHeld a h₁ h₂)

omit [Field F] in
theorem charged (hr : 0<r) (hL : 0<L) {a f : ℕ} (ha : a<r+n) (hf : f<r+n) :
    (MappedMove.ticks q r C.history.length (r+n) L a f+(14+ReverseU.ticks q r L))+1 ≤
      (268+63*q+24*q*q)*(r+Rows.parts (r+n) L)*(C.history.length+1) := by
  have old := MappedMove.charged (q:=q) (k:=C.history.length) hr hL ha hf
  have app := ReverseU.charge q r L hr hL
  have init := Nat.mul_le_mul_right 14 (show 1≤r by omega)
  rw [Nat.one_mul] at init
  have h : r≤(r+Rows.parts (r+n) L)*(C.history.length+1) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have new := Nat.mul_le_mul_left (58+20*q) h
  calc
    _ ≤ (210+43*q+24*q*q)*(r+Rows.parts (r+n) L)*(C.history.length+1)+(58+20*q)*r := by
      nlinarith only [old,app,init]
    _ ≤ _ := by
      rw [show (268+63*q+24*q*q)*(r+Rows.parts (r+n) L)*(C.history.length+1)
        =(210+43*q+24*q*q)*(r+Rows.parts (r+n) L)*(C.history.length+1)+
          (58+20*q)*((r+Rows.parts (r+n) L)*(C.history.length+1)) by ring]
      exact Nat.add_le_add_left new _

end WMI.PivotCache.ReverseMove

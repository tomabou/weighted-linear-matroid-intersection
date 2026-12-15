import WMI.PivotCrossCompactPrepare

/-! The compact crossing suffix accepts a physically executed left operand generator. -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q rows p L valid off lease scratch dst up lp ls rp rs zp zs rowList terms : ℕ}
  {s : State b} {ids : ℕ → ℕ} {D : Cache F rows ((p+1)*L)} {e : F ≃ Fin q}
  {hL : 0<L} {hb : L≤b}


def preparedCode (e : F ≃ Fin q) (left : Cmd) : Cmd :=
  .seq left (.seq (rectRight e q) (.seq (rectBase e q) (block (productBoot q))))

def suffixTicks (q rows k packet : ℕ) :=
  (12+(1+Slice.maskedCost q k packet))+((10+(1+Slice.maskedCost q rows packet))+16)

structure SuffixData (e : F ≃ Fin q) (L valid : ℕ) (D : Cache F rows ((p+1)*L)) (s : State b)
    (off rp rs zp zs : ℕ) (ids : ℕ → ℕ)
    (RF : Fin D.history.length → ℕ → F) (BF : Fin rows → ℕ → F) : Prop where
  right : Slice.PartialSource e s rp rs off L D.history.length (p+1) (p*L+valid) id RF
  base : Slice.PartialSource e s zp zs off L rows (p+1) (p*L+valid) ids BF
  rightIndex : ∀ (i : Fin D.history.length) (j : Fin ((p+1)*L)),
    Slice.zeroAfter off (p*L+valid) RF i (off+j.val)=D.right i j
  baseIndex : ∀ (i : Fin rows) (j : Fin ((p+1)*L)),
    Slice.zeroAfter off (p*L+valid) BF i (off+j.val)=D.base i j

private theorem suffix_mask (z : Reg) (h : PlanReg z) : Slice.MaskKeep z := by
  unfold Slice.MaskKeep
  simp only [PlanReg,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst z <;> decide

private theorem suffix_index {count pos base width : ℕ} {s t : State b}
    {ids : ℕ → ℕ} (IR : IndexCopy.Index s pos count ids) (lo : pos+count≤base)
    (hf : base≤2^b) (fr : Gather.Outside s t base width) : IndexCopy.Index t pos count ids := by
  intro i hi
  rw [fr _ (Or.inl (by rw [word_exact (by omega)];omega))]
  exact IR _ hi

omit [Field F] in
private theorem suffix_retain {f : Fin rows → ℕ → F} {s t : State b} {high width : ℕ}
    (X : Slice.PartialSource e s zp zs off L rows (p+1) (p*L+valid) ids f)
    (hf : high≤2^b) (fr : Gather.Outside s t high width)
    (bound : ∀ i<rows, zp+ids i*zs+(p+2)*q≤high) :
    Slice.PartialSource e t zp zs off L rows (p+1) (p*L+valid) ids f := by
  intro i j lane hl ha hb
  have hHi := bound i.val i.isLt
  have hJ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
  change (j.val+1)*q≤(p+2)*q at hJ
  rw [Nat.succ_mul] at hJ
  apply PlaneTerm.enc_keep e (by omega) ?_ (X i j lane hl ha hb)
  intro a hlo hhi
  exact fr a (Or.inl (by omega))

theorem prepared_exec {left : Cmd} {leftTicks : ℕ} {RF : Fin D.history.length → ℕ → F} {BF : Fin rows → ℕ → F}
    (A : Plan s rows D.history.length (p+1) L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (termLow : terms+D.history.length≤lease)
    (rightRoom : Slice.GatherRoom b q rp terms rs (lease+rows*D.history.length*q) off L D.history.length (p+1) id)
    (baseRoom : Slice.GatherRoom b q zp rowList zs dst off L rows (p+1) ids)
    (IR : IndexCopy.Index s rowList rows ids) (IK : IndexCopy.Index s terms D.history.length id)
    (order : dst+rows*((p+1)*q)≤lease) (fit : lease<2^b)
    (lowRight : ∀ j<D.history.length, rp+j*rs+(p+2)*q≤lease)
    (amount : s.reg 221=word b (p*L+valid)) (amountFit : p*L+valid<2^b)
    (hvalid : valid≤L)
    (extraR : lease+rows*D.history.length*q+p*q+D.history.length*((p+1)*q)≤2^b)
    (extraB : dst+p*q+rows*((p+1)*q)≤2^b)
    (vals : SuffixData e L valid D s off rp rs zp zs ids RF BF)
    (loadLeft : ∃ u, Exec left s leftTicks u ∧
      (∀ z : Reg, (PlanReg z ∨ z=221 ∨ (211≤z.val ∧ z.val<236)) → u.reg z=s.reg z) ∧
      Gather.Outside s u lease (rows*D.history.length*q) ∧
      ∀ lane : Fin b, lane.val<L → Call.InMatrix e u (word b lease) lane 0 D.left) :
    ∃ t, Exec (preparedCode e left) s (leftTicks+suffixTicks q rows D.history.length (p+1)) t ∧
      Call.Args t (word b lease) (rows*D.history.length+D.history.length*(p+1)) up 0
        (rows*D.history.length) rows D.history.length (p+1) ∧
      PanelKernel.Patch t dst scratch rows (p+1) ((p+1)*q) ∧
      (∀ lane : Fin b, lane.val<L → Call.InMatrix e t (word b lease) lane 0 D.left) ∧
      (∀ lane : Fin b, lane.val<L → Call.InMatrix e t (word b lease) lane (rows*D.history.length)
        (MatrixTape.slice (p+1) D.right 0 L lane)) ∧
      StateOf e D t hL hb dst ((p+1)*q) 0 ∧
      (∀ x : Word b, (x.val<dst ∨ dst+rows*((p+1)*q)≤x.val) →
        (x.val<lease ∨ lease+(rows*D.history.length+D.history.length*(p+1))*q≤x.val) → t.mem x=s.mem x) ∧
      (∀ z : Reg, 211≤z.val → z.val<236 → t.reg z=s.reg z) := by
  let rightAt := lease+rows*(D.history.length)*q
  obtain ⟨u,execL,keepL,fL,datL⟩ := loadLeft
  have U := A.frame (fun z hz => keepL z (Or.inl hz))
  have amountU : u.reg 221=word b (p*L+valid) := (keepL _ (Or.inr (Or.inl rfl))).trans amount
  have Lfits : L<2^b := baseRoom.lanes.trans_lt Nat.lt_two_pow_self
  have offLt := baseRoom.off
  let v₀ := execute (rightBoot q) u
  let v := execute setAmount v₀
  have rv : Slice.GatherArgs v q rp terms rs rightAt off L (D.history.length) (p+1) := by
    have R := right_ready (q:=q) U Lfits offLt.le
    exact ⟨R.first,R.table,R.stride,R.left,R.packets,R.dest,R.qword,R.one,R.shift1,R.shift2⟩
  have amtV : v.reg 210=word b (p*L+valid) := amountU
  have iv : IndexCopy.Index v terms (D.history.length) id := suffix_index IK termLow fit.le fL
  have valsV : Slice.PartialSource e v rp rs off L (D.history.length) (p+1) (p*L+valid) id RF :=
    suffix_retain vals.right fit.le fL lowRight
  obtain ⟨w,exR,fR,outR,keepR⟩ := Slice.masked_exec_saved rv rightRoom iv valsV amtV amountFit hvalid extraR
  have exR' : Exec (rectRight e q) u (12+(1+Slice.maskedCost q (D.history.length) (p+1))) w :=
    .seq (block_exec _ _) (.seq (block_exec _ _) exR)
  have W : Plan w rows (D.history.length) (p+1) L off lease scratch dst up lp ls rp rs zp zs rowList terms := by
    apply U.frame
    intro z hz
    have hBoot : Rows.saves z (block (rightBoot q))=true :=
      (Bool.and_eq_true _ _).mp (right_stable z hz) |>.1
    have hAmount : Rows.saves z (block setAmount)=true := by
      have hN : z≠210 := by have hRange := plan_range z hz;intro ez;subst z;omega
      simp [setAmount,block,Rows.saves,Rows.silent,hN]
    exact (keepR z (suffix_mask z hz)).trans
      ((Rows.saved (block_exec setAmount v₀) z hAmount).trans (Rows.saved (block_exec (rightBoot q) u) z hBoot))
  have amountW : w.reg 221=word b (p*L+valid) := (keepR 221 (by unfold Slice.MaskKeep;decide)).trans amountU
  have aFit : rightAt≤2^b := (Nat.le_add_right _ _).trans rightRoom.bound
  have dstFit : dst≤2^b := (Nat.le_add_right _ _).trans baseRoom.bound
  have sourceB : ∀ i<rows, zp+ids i*zs+(p+2)*q≤dst := baseRoom.sourceLow
  have Hleft : ∀ z : Word b, z.val<lease → w.mem z=s.mem z := fun a ha =>
    (fR a (Or.inl (ha.trans_le (Nat.le_add_right _ _)))).trans (fL a (Or.inl ha))
  let x₀ := execute (baseBoot q) w
  let x := execute setAmount x₀
  have bx : Slice.GatherArgs x q zp rowList zs dst off L rows (p+1) := by
    have R := base_ready (q:=q) W Lfits offLt.le
    exact ⟨R.first,R.table,R.stride,R.left,R.packets,R.dest,R.qword,R.one,R.shift1,R.shift2⟩
  have amtX : x.reg 210=word b (p*L+valid) := amountW
  have ix : IndexCopy.Index x rowList rows ids := by
    intro i hi
    change w.mem (word b (rowList+i))=_
    have lo : rowList+i<lease := by have := baseRoom.indicesLow;omega
    rw [Hleft _ (by rw [word_exact (lo.trans fit)];exact lo)]
    exact IR _ hi
  have xFr : Gather.Outside s x lease (2^b) := by
    intro a ha
    rcases ha with ha|ha
    · exact Hleft a ha
    · exact False.elim (by have := a.isLt;omega)
  have valsX : Slice.PartialSource e x zp zs off L rows (p+1) (p*L+valid) ids BF :=
    suffix_retain vals.base fit.le xFr (fun i hi => (sourceB i hi).trans (by omega))
  obtain ⟨y,exB,fB,outB,keepB⟩ := Slice.masked_exec_saved bx baseRoom ix valsX amtX amountFit hvalid extraB
  have exB' : Exec (rectBase e q) w (10+(1+Slice.maskedCost q rows (p+1))) y :=
    .seq (block_exec _ _) (.seq (block_exec _ _) exB)
  have Y : Plan y rows (D.history.length) (p+1) L off lease scratch dst up lp ls rp rs zp zs rowList terms := by
    apply W.frame
    intro z hz
    have hBoot : Rows.saves z (block (baseBoot q))=true :=
      (Bool.and_eq_true _ _).mp (base_stable z hz) |>.1
    have hAmount : Rows.saves z (block setAmount)=true := by
      have hN : z≠210 := by have hRange := plan_range z hz;intro ez;subst z;omega
      simp [setAmount,block,Rows.saves,Rows.silent,hN]
    exact (keepB z (suffix_mask z hz)).trans
      ((Rows.saved (block_exec setAmount x₀) z hAmount).trans (Rows.saved (block_exec (baseBoot q) w) z hBoot))
  let t := execute (productBoot q) y
  obtain ⟨ha,hb'⟩ := product_ready Y
  have execP : Exec (block (productBoot q)) y 16 t := block_exec _ _
  refine ⟨t,.seq execL (.seq exR' (.seq exB' execP)),ha,hb',?_,?_,?_,?_,?_⟩
  · intro lane hl i j
    have E := datL lane hl i j
    rw [word_exact fit,Nat.zero_mul,Nat.add_zero] at E ⊢
    apply PlaneTerm.enc_keep e _ _ E
    · have hi := Nat.mul_le_mul_right ((D.history.length)*q) (Nat.succ_le_of_lt i.isLt)
      have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at hi hj
      have eq : rows*((D.history.length)*q)=rows*(D.history.length)*q := by ring
      rw [eq] at hi
      unfold rightAt at aFit
      omega
    · intro a hlo hhi
      have hi := Nat.mul_le_mul_right ((D.history.length)*q) (Nat.succ_le_of_lt i.isLt)
      have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at hi hj
      have eq : rows*((D.history.length)*q)=rows*(D.history.length)*q := by ring
      rw [eq] at hi
      change y.mem a=u.mem a
      rw [fB _ (Or.inr (by omega))]
      change w.mem a=u.mem a
      exact fR a (Or.inl (by unfold rightAt;omega))
  · intro lane hl i j
    rw [word_exact fit]
    have h : j.val*L+lane.val<(p+1)*L := Address.digit_lt j.isLt hl
    have Eq : Slice.zeroAfter off (p*L+valid) RF i (off+j.val*L+lane.val) =
        MatrixTape.slice (p+1) D.right 0 L lane i j := by
      unfold MatrixTape.slice
      simp only [Matrix.of_apply,MatrixTape.column,Nat.zero_add,dite_eq_left h]
      simpa [Nat.add_assoc] using vals.rightIndex i (⟨j.val*L+lane.val,h⟩ : Fin ((p+1)*L))
    have E := outR i j lane hl
    rw [Eq] at E
    change Enc (Image.codec e) y _ lane _
    apply PlaneTerm.enc_keep e _ _ E
    · have hi := Nat.mul_le_mul_right ((p+1)*q) (Nat.succ_le_of_lt i.isLt)
      have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at hi hj
      have hr := rightRoom.bound
      unfold rightAt;omega
    · intro a hlo _
      exact fB a (Or.inr (by unfold rightAt at hlo;omega))
  · intro i j
    have hj : j.val/L<p+1 := (Nat.div_lt_iff_lt_mul hL).mpr j.isLt
    let packet : Fin (p+1) := ⟨j.val/L,hj⟩
    let ln := lane j hL hb
    have v := outB i packet ln (Nat.mod_lt _ hL)
    have eq : off+packet.val*L+ln.val=off+j.val := by
      change off+(j.val/L)*L+j.val%L=_
      rw [Nat.mul_comm (j.val/L) L,Nat.add_assoc,Nat.div_add_mod]
    rw [eq,vals.baseIndex i j] at v
    change Enc (Image.codec e) y (word b (dst+i.val*((p+1)*q)+packet.val*q)) ln (D.base i j)
    exact v
  · intro a hB hL'
    change y.mem a=s.mem a
    have eq₁ : (rows*(D.history.length)+(D.history.length)*(p+1))*q=rows*(D.history.length)*q+(D.history.length)*((p+1)*q) := by ring
    have eq₂ : rows*(D.history.length)*q=rows*((D.history.length)*q) := by ring
    change a.val<lease ∨ lease+(rows*(D.history.length)+(D.history.length)*(p+1))*q≤a.val at hL'
    rw [eq₁] at hL'
    rw [fB a hB]
    change w.mem a=s.mem a
    rw [fR a (by unfold rightAt;omega)]
    change u.mem a=s.mem a
    exact fL a (by omega)
  · intro z h₀ h₁
    have hp := prep_high (q:=q) z (by omega) (by intro he;subst z;omega)
    simp only [prepare,Rows.saves,Bool.and_eq_true] at hp
    have rightS := hp.2.1
    have baseS := hp.2.2.1
    have prodS := hp.2.2.2
    simp only [rightCmd,Rows.saves,Bool.and_eq_true] at rightS
    simp only [baseCmd,Rows.saves,Bool.and_eq_true] at baseS
    have amountS : Rows.saves z (block setAmount)=true := by
      have H : z≠210 := by intro eq;subst z;omega
      simp [setAmount,block,Rows.saves,Rows.silent,H]
    have fixS : Slice.MaskKeep z := Or.inr ⟨h₀,h₁⟩
    exact (Rows.saved execP z prodS).trans
      ((keepB z fixS).trans ((Rows.saved (block_exec setAmount x₀) z amountS).trans
        ((Rows.saved (block_exec (baseBoot q) w) z baseS.1).trans
        ((keepR z fixS).trans ((Rows.saved (block_exec setAmount v₀) z amountS).trans
          ((Rows.saved (block_exec (rightBoot q) u) z rightS.1).trans (keepL z (Or.inr (Or.inr ⟨h₀,h₁⟩)))))))))

end WMI.PivotCache.CrossBlock


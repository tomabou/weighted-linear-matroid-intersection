import WMI.PivotCrossPrepare

/-! # The corrected local block from original packed resident entries -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q rows p L off lease scratch dst up lp ls rp rs zp zs rowList terms : ℕ}
  {s t : State b} {ids : ℕ → ℕ} {D : Cache F rows (p*L)} {e : F ≃ Fin q}
  {hL : 0<L} {hb : L≤b}

structure SourceData (e : F ≃ Fin q) (L : ℕ) (D : Cache F rows (p*L)) (s : State b)
    (off lp ls rp rs zp zs : ℕ) (ids : ℕ → ℕ)
    (RF : Fin D.history.length → ℕ → F) (BF : Fin rows → ℕ → F) : Prop where
  left : ∀ (i : Fin rows) (j : Fin D.history.length) (lane : Fin b), lane.val<L →
    Enc (Image.codec e) s (word b (lp+ids i.val*ls+j.val*q)) lane (D.left i j)
  right : Slice.Source e s rp rs L D.history.length p id RF
  base : Slice.Source e s zp zs L rows p ids BF
  rightIndex : ∀ (i : Fin D.history.length) (j : Fin (p*L)), RF i (off+j.val)=D.right i j
  baseIndex : ∀ (i : Fin rows) (j : Fin (p*L)), BF i (off+j.val)=D.base i j

theorem prepare_meaning {RF : Fin D.history.length → ℕ → F} {BF : Fin rows → ℕ → F}
    (H : SourceData e L D s off lp ls rp rs zp zs ids RF BF)
    (rR : Slice.GatherRoom b q rp terms rs (lease+rows*D.history.length*q) off L D.history.length p id)
    (rB : Slice.GatherRoom b q zp rowList zs dst off L rows p ids)
    (fit : lease<2^b)
    (h : Raw (L:=L) s t q rows D.history.length p off lease dst lp ls rp rs zp zs ids) :
    (∀ lane : Fin b, lane.val<L → Call.InMatrix e t (word b lease) lane 0 D.left) ∧
    (∀ lane : Fin b, lane.val<L → Call.InMatrix e t (word b lease) lane (rows*D.history.length)
      (MatrixTape.slice p D.right 0 L lane)) ∧
    StateOf e D t hL hb dst (p*q) 0 := by
  obtain ⟨hl,hr,hB⟩ := h
  have rV := Slice.gather_effect rR H.right hr
  have bV := Slice.gather_effect rB H.base hB
  refine ⟨?_,?_,?_⟩
  · intro lane hLane i j
    rw [word_exact fit,Nat.zero_mul,Nat.add_zero]
    exact Gather.copy_enc e lane (fun z hz => hl i.val i.isLt j.val j.isLt z hz)
      (H.left i j lane hLane)
  · intro lane hLane i j
    rw [word_exact fit]
    have K := rV i j lane hLane
    have len : j.val*L+lane.val<p*L := Address.digit_lt j.isLt hLane
    have E : RF i (off+j.val*L+lane.val)=MatrixTape.slice p D.right 0 L lane i j := by
      have V := H.rightIndex i (⟨j.val*L+lane.val,len⟩ : Fin (p*L))
      unfold MatrixTape.slice
      simp only [Matrix.of_apply,MatrixTape.column,Nat.zero_add,dite_eq_left len]
      exact (by simpa [Nat.add_assoc] using V)
    rwa [E] at K
  · intro i j
    have hj : j.val/L<p := (Nat.div_lt_iff_lt_mul hL).mpr j.isLt
    let p' : Fin p := ⟨j.val/L,hj⟩
    let z := lane j hL hb
    have Bv := bV i p' z (Nat.mod_lt _ hL)
    have ix : off+p'.val*L+z.val=off+j.val := by
      change off+(j.val/L)*L+j.val%L=off+j.val
      rw [Nat.mul_comm (j.val/L) L,Nat.add_assoc,Nat.div_add_mod]
    rw [ix,H.baseIndex i j] at Bv
    simpa [StateOf] using Bv

def command (e : F ≃ Fin q) (inner : Cmd) : Cmd :=
  .seq (prepare q) (.seq inner (afterProduct e))

/-- A complete execution from resident, *uncorrected* packed source
entries, including actual operand gathering and the corrected product.
Only the target interval is placed in the crossing output arena. -/
theorem run {N space : ℕ} {α time : ℝ} {inner : Cmd}
    {RF : Fin D.history.length → ℕ → F} {BF : Fin rows → ℕ → F}
    (kern : ∀ v : State b, Call.Args v (word b lease)
      (rows*D.history.length+D.history.length*p) up 0 (rows*D.history.length) rows D.history.length p →
      ∃ w ticks ptr step, Exec inner v ticks w ∧ ((ticks+1:ℕ):ℝ)≤time*(up:ℝ)^α ∧
        Call.Product e v w (word b lease) ((N+2)^space) 0 (rows*D.history.length) rows D.history.length p ptr step)
    (Ap : Plan s rows D.history.length p L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (hL : 0<L) (hb : L≤b)
    (leftRoom : IndexCopy.RectRoom b q lp rowList terms ls q lease rows D.history.length ids id)
    (rightRoom : Slice.GatherRoom b q rp terms rs (lease+rows*D.history.length*q) off L D.history.length p id)
    (baseRoom : Slice.GatherRoom b q zp rowList zs dst off L rows p ids)
    (IR : IndexCopy.Index s rowList rows ids) (IK : IndexCopy.Index s terms D.history.length id)
    (sep : dst+rows*(p*q)≤scratch) (hs : scratch+q≤lease) (hf : lease<2^b)
    (bankFit : (rows*D.history.length+D.history.length*p)*q≤(N+2)^space)
    (lowRight : ∀ j<D.history.length, rp+j*rs+(p+1)*q≤lease)
    (values : SourceData e L D s off lp ls rp rs zp zs ids RF BF) :
    ∃ t ticks, Exec (command e inner) s ticks t ∧
      ((ticks+1:ℕ):ℝ)≤time*(up:ℝ)^α+(prepTicks q rows D.history.length p:ℝ)+
        (2+PlaneRect.rectCost q rows p) ∧
      (∀ i j, Enc (Image.codec e) t (word b (dst+i.val*(p*q)+(j.val/L)*q))
        (lane j hL hb) (D.eval i j)) ∧
      (∀ a : Word b, (a.val<dst ∨ dst+rows*(p*q)≤a.val) →
        (a.val<scratch ∨ scratch+q≤a.val) →
        (a.val<lease ∨ lease+(N+2)^space≤a.val) → t.mem a=s.mem a) := by
  obtain ⟨v,he,A,P,D',fr⟩ := prepare_exec Ap leftRoom rightRoom baseRoom IR IK
    (sep.trans (by omega)) lowRight
  obtain ⟨x,jp,ptr,step,hr,cost,out⟩ := kern v A
  obtain ⟨y,hy,fY,res⟩ := finish hr hL hb (le_rfl : p*q≤p*q) sep
    (by rw [word_exact hf]; exact hs) P
    (prepare_meaning (hL:=hL) (hb:=hb) values rightRoom baseRoom hf D').2.2
    (prepare_meaning (hL:=hL) (hb:=hb) values rightRoom baseRoom hf D').1
    (prepare_meaning (hL:=hL) (hb:=hb) values rightRoom baseRoom hf D').2.1 out
  have offFit : ((word b lease).val)=lease := word_exact hf
  refine ⟨y,_,.seq he hy,?_,res,?_⟩
  · push_cast at cost ⊢
    linarith
  · intro a hB hS hK
    have f := fY a hB hS (by rw [offFit]; exact hK)
    refine f.trans (fr a hB (hK.imp id fun h => ?_))
    omega

end WMI.PivotCache.CrossBlock


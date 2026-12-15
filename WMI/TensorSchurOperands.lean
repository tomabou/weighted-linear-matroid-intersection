import WMI.TensorSchurRight
import WMI.TensorSchurBroadcast
import WMI.CostProfileGroupRoom

/-! One actual group preparation program: plane-packed selected rows,
broadcast coefficients, and the standard native wide multiplication ABI. -/
namespace WMI.Cost.ProfileDriver.Groups.ABI
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.TensorPrune
variable {F : Type} [Field F] {b q w m k cap cols src off valid lease n : ℕ}
variable {s : State b} {g : Layout}

def lower (e : F ≃ Fin q) : Cmd :=
  .seq (block (setup q)) (.seq (SchurTile.rightCode e)
    (.seq (block toBroadcast) (.seq (SchurBroadcast.code q) (block toMultiply))))

def lowerTicks (q m k cols : ℕ) :=
  80+6*cols+WMI.PivotCache.IndexCopy.rectCost q k cols+
    TailRows.ticks q k+Broadcast.ticks q (m*k)

omit [Field F] in
theorem broadcast_keeps (q : ℕ) {z : Reg} (h : 38<z.val) :
    Rows.saves z (SchurBroadcast.code q)=true := by
  have hn (r : Reg) (hr : r.val≤38) : z≠r := by intro eq;rw [eq] at h;omega
  simp [SchurBroadcast.code,SchurBroadcast.setup,Broadcast.fill,Broadcast.item,Broadcast.before,
    Broadcast.after,Broadcast.inner,Broadcast.one,block,Rows.saves,Rows.silent,
    hn 30 (by decide),hn 31 (by decide),hn 32 (by decide),hn 33 (by decide),
    hn 34 (by decide),hn 35 (by decide),hn 36 (by decide),hn 37 (by decide),hn 38 (by decide)]

theorem lower_exec (e : F ≃ Fin q) {M : Matrix (Fin m) (Fin g.columns) F}
    (sel : Fin k → Fin m) (D : Matrix (Fin m) (Fin k) F)
    (P : PackedMat e s g src M) (I : Augment.Tape s (GatherSetup.outputAt w m k) sel)
    (Lhs : Broadcast.Raw e s (SchurCoeffBridge.targetAt q w m k) D)
    (A : Boot s w m k cap)
    (gSrc : s.reg 174=word b src) (gPitch : s.reg 177=word b (rowWords g q))
    (gOff : s.reg 180=word b off) (gCols : s.reg 181=word b cols)
    (gVal : s.reg 182=word b valid) (gL : s.reg 234=word b g.lanes)
    (Cut : SchurTile.Cut g off cols valid g.lanes)
    (hSrc : src+m*rowWords g q≤w) (hLn : 0<g.lanes) (hW : g.lanes≤b)
    (R : Geom b q w m k cap cols lease) :
    ∃ t, Exec (lower e) s (lowerTicks q m k cols) t ∧ Protected s t ∧
      Load.Outside s t (suffix q w m k) (groupSpan q m k cap lease) ∧
      Call.Args t (word b (bankAt q w m k cap)) (m*k+k*cols) m 0 (m*k) m k cols ∧
      (∀ l : Fin b, Call.InMatrix e t (word b (bankAt q w m k cap)) l 0 D) ∧
      (∀ l : Fin b, l.val<g.lanes →
        Call.InMatrix e t (word b (bankAt q w m k cap)) l (m*k) (SchurTile.rhs M sel off cols l)) := by
  let u := execute (setup q) s
  obtain ⟨U,h117,um⟩ := setup_exec (q:=q) A
  have B := gather_args U h117 (show u.reg 174=_ from gSrc) (show u.reg 163=_ from A.selected)
    (show u.reg 180=_ from gOff) (show u.reg 181=_ from gCols) (show u.reg 177=_ from gPitch)
  obtain ⟨rr,cf,srcLo⟩ := gather_room R hSrc Cut.within sel
  let idOf : ℕ → ℕ := fun j => if hj : j<k then (sel ⟨j,hj⟩).val else 0
  have hId (j : Fin k) : idOf j.val=(sel j).val := by simp [idOf,j.isLt]
  have Ir : WMI.PivotCache.IndexCopy.Index u (GatherSetup.outputAt w m k) k idOf := by
    intro j hj
    rw [um,show idOf j=(sel ⟨j,hj⟩).val from hId ⟨j,hj⟩]
    exact I ⟨j,hj⟩
  have Pu : PackedMat e u g src M := by
    intro i j hj l hl hh x
    unfold hit
    rw [um]
    exact P i j hj l hl hh x
  obtain ⟨v,hv,Fv,Kv,right⟩ := SchurTile.right_exec e sel hId B Ir rr cf R.rowTape
    srcLo Pu Cut gVal gL hLn hW R.tail
  have hvArgs : Slots v q w m k cap := by
    -- Actual implementation does not touch these six low registers.
    have sR (z : Reg) (hz : z.val<183) : Rows.saves z (SchurTile.rightCode e)=true := by
      simp [SchurTile.rightCode,Rows.saves,SchurGather.group_saves q (.inl hz),
        SchurTile.tail_saves e (by omega : z.val<239 ∨ 253<z.val)]
    exact U.saved (fun z _ hi => Rows.saved hv z (sR z (by omega)))
  let x := execute toBroadcast v
  have vm : v.reg 176=word b m := (Kv 176 (by decide) (by decide)).trans A.height
  have vk : v.reg 163=word b k := (Kv 163 (by decide) (by decide)).trans A.selected
  obtain ⟨x117,x118,x119,x120,xm⟩ := broadcast_args hvArgs vm vk
  have Lh : Broadcast.Raw e x (SchurCoeffBridge.targetAt q w m k) D := by
    intro i j
    have hmk := Nat.mul_le_mul_right k (show i.val+1≤m from i.isLt)
    rw [Nat.succ_mul] at hmk
    have hj := j.isLt
    have rlo : SchurCoeffBridge.targetAt q w m k+(i.val*k+j.val)<suffix q w m k := by
      unfold suffix
      omega
    have hk₁ : suffix q w m k≤rightAt q w m k cap :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have hFit : suffix q w m k≤2^b := by have := R.bankFit; unfold bankAt at *;omega
    have hp : SchurCoeffBridge.targetAt q w m k+(i.val*k+j.val)<2^b := rlo.trans_le hFit
    rw [xm,Fv _ (.inl (by rw [word_exact hp]; exact rlo.trans_le hk₁))
      (.inl (by rwa [word_exact hp])),um]
    exact Lhs i j
  obtain ⟨y,hy,Fy,left⟩ := SchurBroadcast.exec e D x117 x118 x119 x120 Lh
    R.coeff R.broadcastEnd R.areaFit R.qFit
  have sk (r : Reg) (h : r.val<117 ∨ 120<r.val) (h₂ : 38<r.val) : y.reg r=v.reg r := by
    rw [Rows.saved hy r (broadcast_keeps q h₂)]
    exact Rows.saved (block_exec toBroadcast v) r (broadcast_saves r h)
  have hyArgs := hvArgs.saved (fun z hlo hhi => sk z (.inl (by omega)) (by omega))
  have hyM : y.reg 176=word b m := (sk 176 (by decide) (by decide)).trans vm
  have hyK : y.reg 163=word b k := (sk 163 (by decide) (by decide)).trans vk
  have hyCols : y.reg 181=word b cols :=
    (sk 181 (by decide) (by decide)).trans ((Kv 181 (by decide) (by decide)).trans gCols)
  let t := execute toMultiply y
  obtain ⟨T,tm⟩ := multiply_args hyArgs hyM hyK hyCols
  have argsMemory : t.mem=y.mem := tm
  have E : Exec (lower e) s _ t := .seq (block_exec _ _)
    (.seq hv (.seq (block_exec _ _) (.seq hy (block_exec _ _))))
  have E' : Exec (lower e) s (lowerTicks q m k cols) t := by
    have hLen : (setup q).length=21 := rfl
    have hB : toBroadcast.length=4 := rfl
    have hM : toMultiply.length=9 := rfl
    unfold lowerTicks
    rw [hLen,hB,hM] at E
    convert E using 1
    omega
  refine ⟨t,E',?_,?_,T,?_,?_⟩
  · intro z hlo hlo' hz
    have hhi : z.val≤238 := by omega
    have hne : z≠255 := by intro E;rw [E] at hhi;contradiction
    rw [Rows.saved (block_exec toMultiply y) z (multiply_saves z (by omega) hne),
      sk z (.inr (by omega)) (by omega),Kv z hlo (by omega)]
    exact Rows.saved (block_exec (setup q) s) z (setup_saves q z (by omega))
  · intro a ha
    have capRoom := R.colTape
    have hB : bankAt q w m k cap≤rightAt q w m k cap := Nat.le_add_right _ _
    have hEnd := data_end (q:=q) (w:=w) (m:=m) (k:=k) (cap:=cap) (lease:=lease)
    have hTail := (tail_end (q:=q) (w:=w) (m:=m) (k:=k) (lease:=lease)
      (cap:=cap) (cols:=cols) (by unfold bankAt at capRoom;omega))
    unfold groupEnd at hEnd hTail
    change (a.val<suffix q w m k ∨ suffix q w m k+groupSpan q m k cap lease≤a.val) at ha
    rw [tm,Fy a (by unfold rightAt at hB hTail;omega),xm,Fv a (by omega) (by omega),um]
  · intro l
    unfold Call.InMatrix
    rw [R.bankWord,Nat.zero_mul,Nat.add_zero]
    intro i j a
    unfold hit
    rw [argsMemory]
    exact left l i j a
  · intro l hl
    unfold Call.InMatrix
    rw [R.bankWord,←rightAt]
    intro i j a
    have bf : rightAt q w m k cap+i.val*(cols*q)+j.val*q+(e a).val<2^b := by
      have hx := (e a).isLt
      have hm := Nat.mul_le_mul_right (cols*q) (show i.val+1≤k from i.isLt)
      have hn := Nat.mul_le_mul_right q (show j.val+1≤cols from j.isLt)
      rw [Nat.succ_mul] at hm hn
      have := R.tail
      omega
    have heq : slot (Image.codec e) (word b (rightAt q w m k cap+i.val*(cols*q)+j.val*q)) a =
        word b (rightAt q w m k cap+i.val*(cols*q)+j.val*q+(e a).val) := wAdd _ _
    unfold hit
    rw [tm,Fy _ (Or.inr (by rw [heq,word_exact bf,←rightAt];omega)),xm]
    exact right l hl i j a

end WMI.Cost.ProfileDriver.Groups.ABI

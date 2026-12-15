import WMI.PivotReverseMove

/-! # One exact mapped pivot through a suspended dual-view bank -/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n L g N fwd inv mapBase spill scan ub bb : ℕ}
  {s t : State b} {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b}
  {C : Cache F r (r+n)} {i : Fin r} {j : Fin n}
  {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r}
  {P : Fin (r+n) ≃ Fin (r+n)}

def mappedReverse (e : F ≃ Fin q) (g : ℕ) :=
  Cmd.seq (block (restore g)) (.seq (ReverseMove.code e) (block (save g)))

def reverseBill (q g r k total L logical phys : ℕ) :=
  (g+32)+(MappedMove.ticks q r k total L logical phys+(14+ReverseU.ticks q r L)+(g+32))

theorem mappedReverse_exec (H : Suspended e (CrossBlock.permute P C) s hL hb g N) (head : Header s N)
    (hCap : C.history.length<Cost.blockSize r) (a : Labels.Args s fwd inv i j)
    (p : Labels.Image s fwd inv z.labels) (M : Position.Image s mapBase P)
    (mPtr : s.reg 99=word b mapBase) (lo : inv+(r+n)≤mapBase)
    (hi : mapBase+(r+n)≤ptr g N) (fwd1 : 1<fwd) (eval : C.eval=z.A)
    (S : ReverseMove.Header s spill (raw g N) scan ub r q L)
    (sPtr : s.reg 211=word b spill)
    (metaBand : spill+22≤fwd ∨ inv+(r+n)≤spill ∧ spill+22≤ptr g N)
    (R : ReverseU.Room b q r L (raw g N) scan ub C.history.length)
    (sep : top (raw g N) q r (r+n) L≤scan)
    (baseHigh : ub+(C.history.length+1)*Rows.stride r q L≤bb)
    (baseFit : bb+(r+n)*Rows.stride r q L≤2^b)
    (U : ReverseU.Image e (CrossBlock.permute P C) s ub L hL hb)
    (B : CrossBlock.BaseTranspose e (CrossBlock.permute P C) s bb L hL hb) :
    ∃ t, Exec (mappedReverse e g) s
      (reverseBill q g r C.history.length (r+n) L (z.free j).val (P.symm (z.free j)).val) t ∧
      Suspended e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) t hL hb g N ∧
      ReverseU.Image e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) t ub L hL hb ∧
      CrossBlock.BaseTranspose e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) t bb L hL hb ∧
      Labels.Image t fwd inv (z.swap i j).labels ∧ Position.Image t mapBase P ∧
      (C.push (C.prepare i (z.free j))).eval=(z.swap i j).A ∧
      (C.push (C.prepare i (z.free j))).history.length≤Cost.blockSize r ∧
      Header t N ∧ Controls s t ∧ ReverseMove.Header t spill (raw g N) scan ub r q L ∧
      t.reg 211=word b spill ∧
      (∀ x : Word b, (x.val<fwd ∨ inv+(r+n)≤x.val) →
        (x.val<ptr g N ∨ top (raw g N) q r (r+n) L≤x.val) →
        (x.val<scan ∨ scan+r≤x.val) →
        (x.val<ub+C.history.length*Rows.stride r q L ∨
          ub+(C.history.length+1)*Rows.stride r q L≤x.val) → t.mem x=s.mem x) := by
  obtain ⟨v,rs,vm,V,regsV⟩ := resume H head
  have controlsV := controls_resume regsV
  have Aa := input_controls a controlsV
  have pLow : inv+(r+n)≤ptr g N := lo.trans (by omega)
  have pv := PackedPrep.labels_keep p (raw:=raw g N)
    (pLow.trans (Nat.le_add_right _ _)) (fun x _ => congrFun vm x)
  have mv := M.frame (t:=v) (fun x _ _ => congrFun vm x)
  have hiV : mapBase+(r+n)≤raw g N := hi.trans (Nat.le_add_right _ _)
  have mpv := (regsV 99 (by decide) (by decide) (by decide) (by decide) (by decide)).trans mPtr
  have spv := (regsV 211 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sPtr
  have belowPtr : fwd≤ptr g N := (Nat.le_add_right _ _).trans
    (p.bound.lo.trans ((Nat.le_add_right _ _).trans pLow))
  have fits : ptr g N≤2^b := (Nat.le_add_right _ _).trans ((raw_le _ _ _ _ _).trans V.ready.fit.le)
  have metaLow : spill+22≤ptr g N :=
    metaBand.elim (fun h => h.trans belowPtr) And.right
  have metaFit : spill+22≤2^b := metaLow.trans fits
  have sv := S.keep (fun x _ _ => congrFun vm x) metaFit
  have uFit : ub+(CrossBlock.permute P C).history.length*Rows.stride r q L≤2^b := by
    rw [CrossBlock.permute_length]
    have hh := R.endFit
    rw [Nat.succ_mul] at hh
    omega
  have uv := ReverseMove.u_keep U uFit (fun x _ _ => congrFun vm x)
  have bv := CrossBlock.BaseTranspose.keep B baseFit (fun x _ _ => congrFun vm x)
  obtain ⟨w,piv,prim,rel,back,labels,mp,opt,cap,metaW,metaPtr,controlsW,cols,lanes,outside⟩ :=
    ReverseMove.exec V.ready hCap Aa pv mv mpv lo hiV V.columns V.lanes eval sv spv (metaBand.imp id (fun h => ⟨h.1,h.2.trans (Nat.le_add_right _ _)⟩)) R sep baseHigh baseFit uv bv
  have laneLe : 1<2^b := by have := Nat.lt_two_pow_self (n:=b); omega
  have one := word_exact (b:=b) laneLe
  have fieldSmall : 1<scan := fwd1.trans_le (belowPtr.trans
    ((Nat.le_add_right _ _).trans ((raw_le _ _ _ _ _).trans sep)))
  have cmp : 1<ub+C.history.length*Rows.stride r q L := by have := R.order; omega
  have headW : Header w N := by
    unfold Header at *
    rw [outside _ (Or.inl (by rw [one]; exact fwd1))
      (Or.inl (by rw [one]; exact fwd1.trans_le (belowPtr.trans (Nat.le_add_right _ _))))
      (Or.inl (by rw [one]; exact fieldSmall)) (Or.inl (by rw [one];exact cmp)),vm]
    exact head
  let D := CrossBlock.permute P (C.push (C.prepare i (z.free j)))
  have valid : Live e D w hL hb (raw g N) :=
    ⟨prim,by rw [CrossBlock.permute_length]; exact cap.trans (by
        unfold Cost.blockSize;have := Nat.sqrt_le_self r;omega),cols,lanes⟩
  obtain ⟨t,st,fr,H'⟩ := suspend valid headW
  have p' : Labels.Image t fwd inv (z.swap i j).labels :=
    PackedPrep.labels_keep labels pLow (fun a ha => fr a (Or.inl ha))
  have mp' : Position.Image t mapBase P := mp.frame (fun a _ ha => fr a (Or.inl (ha.trans_le hi)))
  have headT : Header t N := by
    unfold Header at *
    rw [fr _ (Or.inl (by rw [one];exact fwd1.trans_le belowPtr))]
    exact headW
  have phaseHigh : ptr g N+13≤ub := by
    change raw g N≤ub
    have h₁ := raw_le (raw g N) q r (r+n) L
    exact h₁.trans (sep.trans ((Nat.le_add_right _ _).trans R.order))
  have updFit : ub+D.history.length*Rows.stride r q L≤2^b := by
    have h := R.endFit
    unfold D
    simp only [CrossBlock.permute_length,Cache.push,List.length_append,List.length_singleton]
    exact h
  have relT := ReverseMove.u_keep rel updFit (fun x ha _ => fr x (Or.inr (phaseHigh.trans ha)))
  have backT : CrossBlock.BaseTranspose e D t bb L hL hb := CrossBlock.BaseTranspose.keep back baseFit
    (fun x ha _ => fr x (Or.inr (phaseHigh.trans (by omega))))
  have metaT : ReverseMove.Header t spill (raw g N) scan ub r q L :=
    metaW.keep (fun x _ ha=>fr x (Or.inl (ha.trans_le metaLow))) metaFit
  have regT : t.reg 211=word b spill :=
    (Rows.saved st 211 (save_saves g 211 (by decide) (by decide) (by decide) (by decide))).trans metaPtr
  refine ⟨t,.seq rs (.seq piv st),H',relT,backT,p',mp',opt,cap,headT,
    (fun x hx => (controls_save st x hx).trans ((controlsW x hx).trans (controlsV x hx))),metaT,regT,?_⟩
  intro x hx hB hS hU
  have l := raw_le (raw g N) q r (r+n) L
  have frame1 : x.val < raw g N ∨ top (raw g N) q r (r+n) L≤x.val :=
    hB.imp (fun h => h.trans_le (Nat.le_add_right _ _)) id
  have frame2 : x.val < ptr g N ∨ ptr g N+13≤x.val := hB.imp id (fun h => l.trans h)
  exact (fr x frame2).trans ((outside x hx frame1 hS hU).trans (congrFun vm x))

end WMI.PivotCache.Bank

import WMI.PivotCrossBoot

/-! # All three operands physically produced by one charged trace -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b q rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms : ℕ}
  {s t : State b} {ids : ℕ → ℕ}

def Raw {L : ℕ} (s t : State b) (q rows k p off lease dst lp ls rp rs zp zs : ℕ)
    (ids : ℕ → ℕ) : Prop :=
  (∀ i<rows, ∀ j<k, ∀ z<q, t.mem (word b (lease+i*(k*q)+j*q+z)) =
    s.mem (word b (lp+ids i*ls+j*q+z))) ∧
  (∀ i<k, ∀ j<p, ∀ z<q, t.mem (word b (lease+rows*k*q+i*(p*q)+j*q+z)) =
    Slice.blend (s.mem (word b (rp+i*rs+j*q+z))) (s.mem (word b (rp+i*rs+(j+1)*q+z))) off L) ∧
  (∀ i<rows, ∀ j<p, ∀ z<q, t.mem (word b (dst+i*(p*q)+j*q+z)) =
    Slice.blend (s.mem (word b (zp+ids i*zs+j*q+z))) (s.mem (word b (zp+ids i*zs+(j+1)*q+z))) off L)

private theorem keep_index {a w count pos : ℕ} {ids : ℕ → ℕ}
    (I : IndexCopy.Index s pos count ids) (h₀ : pos+count≤a) (h₁ : a≤2^b)
    (fr : Gather.Outside s t a w) : IndexCopy.Index t pos count ids := by
  intro j hj
  rw [fr _ (Or.inl (by rw [word_exact (by omega)];omega))]
  exact I _ hj

theorem prepare_exec
    (A : Plan s rows k p L off lease scratch dst up lp ls rp rs zp zs rowList terms)
    (leftRoom : IndexCopy.RectRoom b q lp rowList terms ls q lease rows k ids id)
    (rightRoom : Slice.GatherRoom b q rp terms rs (lease+rows*k*q) off L k p id)
    (baseRoom : Slice.GatherRoom b q zp rowList zs dst off L rows p ids)
    (IR : IndexCopy.Index s rowList rows ids) (IK : IndexCopy.Index s terms k id)
    (order : dst+rows*(p*q)≤lease)
    (lowRight : ∀ j<k, rp+j*rs+(p+1)*q≤lease) :
    ∃ t, Exec (prepare q) s (prepTicks q rows k p) t ∧
      Call.Args t (word b lease) (rows*k+k*p) up 0 (rows*k) rows k p ∧
      PanelKernel.Patch t dst scratch rows p (p*q) ∧
      Raw (L:=L) s t q rows k p off lease dst lp ls rp rs zp zs ids ∧
      (∀ a : Word b, (a.val<dst ∨ dst+rows*(p*q)≤a.val) →
        (a.val<lease ∨ lease+(rows*k+k*p)*q≤a.val) → t.mem a=s.mem a) := by
  let l := execute (leftBoot q) s
  obtain ⟨u,heL,_,fL,dataL⟩ := IndexCopy.rect_exec (left_ready A) leftRoom IR IK
  have hL : Exec (leftCmd q) s (10+IndexCopy.rectCost q rows k) u :=
    .seq (block_exec _ _) heL
  have Au := A.frame (fun z hz => Rows.saved hL _ (left_stable z hz))
  have ol : lease≤2^b := (Nat.le_add_right _ _).trans leftRoom.endFit
  have ol' : lease+rows*k*q≤2^b := (Nat.le_add_right _ _).trans rightRoom.bound
  have termsLow := leftRoom.colIndexLow
  have rowsLow := baseRoom.indicesLow
  have hfB := baseRoom.bound
  have offLt : off<L := baseRoom.off
  have Lfits : L<2^b := baseRoom.lanes.trans_lt Nat.lt_two_pow_self
  have IKu := keep_index IK termsLow ol fL
  let rr := execute (rightBoot q) u
  obtain ⟨v,heR,_,fR,dR⟩ := Slice.gather_exec (right_ready Au Lfits offLt.le) rightRoom IKu
  have hR : Exec (rightCmd q) u (12+Slice.gatherCost q k p) v :=
    .seq (block_exec _ _) heR
  have Av := Au.frame (fun z hz => Rows.saved hR _ (right_stable z hz))
  have preserve (a : Word b) (ha : a.val<lease) : v.mem a=s.mem a := by
    exact (fR a (Or.inl (ha.trans_le (Nat.le_add_right _ _)))).trans (fL a (Or.inl ha))
  have IRv : IndexCopy.Index v rowList rows ids := by
    intro i hi
    rw [preserve _ (by rw [word_exact (by omega)];omega)]
    exact IR _ hi
  let bb := execute (baseBoot q) v
  obtain ⟨w,heB,_,fB,dB⟩ := Slice.gather_exec (base_ready Av Lfits offLt.le) baseRoom IRv
  have hB : Exec (baseCmd q) v (10+Slice.gatherCost q rows p) w :=
    .seq (block_exec _ _) heB
  have Aw := Av.frame (fun z hz => Rows.saved hB _ (base_stable z hz))
  let t := execute (productBoot q) w
  obtain ⟨hCall,hPatch⟩ := product_ready Aw
  have hProd : Exec (block (productBoot q)) w 16 t := block_exec _ _
  refine ⟨t,.seq hL (.seq hR (.seq hB hProd)),hCall,hPatch,⟨?_,?_,?_⟩,?_⟩
  · intro i hi j hj z hz
    have hd := Nat.mul_le_mul_right (k*q) (Nat.succ_le_of_lt hi)
    have hk := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hd hk
    have hm : rows*k*q=rows*(k*q) := Nat.mul_assoc _ _ _
    have hAddr : lease+i*(k*q)+j*q+z<lease+rows*k*q := by omega
    have fw := word_exact (hAddr.trans_le ol')
    change w.mem _=_
    rw [fB _ (Or.inr (by rw [fw];omega))]
    change v.mem _=_
    rw [fR _ (Or.inl (by rw [fw];omega))]
    exact dataL _ hi _ hj _ hz
  · intro i hi j hj z hz
    have hs := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
    have hh := Nat.mul_le_mul_right (p*q) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hs hh
    have rbound := rightRoom.bound
    have hf : (word b (lease+rows*k*q+i*(p*q)+j*q+z)).val =
        lease+rows*k*q+i*(p*q)+j*q+z := word_exact (by omega)
    change w.mem _=_
    rw [fB _ (Or.inr (by rw [hf];omega))]
    change v.mem _=_
    rw [dR _ hi _ hj _ hz]
    have hLo := lowRight i hi
    rw [Nat.succ_mul] at hLo
    have first : rp+i*rs+j*q+z<lease := by omega
    have second : rp+i*rs+(j+1)*q+z<lease := by rw [Nat.succ_mul];omega
    change Slice.blend (u.mem (word b (rp+i*rs+j*q+z))) (u.mem (word b (rp+i*rs+(j+1)*q+z))) off L=_
    rw [fL _ (Or.inl (by rw [word_exact (first.trans_le ol)];exact first)),
      fL _ (Or.inl (by rw [word_exact (second.trans_le ol)];exact second))]
    rfl
  · intro i hi j hj z hz
    change w.mem _=_
    rw [dB _ hi _ hj _ hz]
    have hs := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hs
    have hLo := baseRoom.sourceLow i hi
    rw [Nat.succ_mul] at hLo
    have first : zp+ids i*zs+j*q+z<lease := by omega
    have second : zp+ids i*zs+(j+1)*q+z<lease := by rw [Nat.succ_mul];omega
    change Slice.blend (v.mem (word b _)) (v.mem (word b _)) off L=_
    rw [preserve _ (by rw [word_exact (first.trans_le ol)];exact first),
      preserve _ (by rw [word_exact (second.trans_le ol)];exact second)]
  · intro a hBase hLease
    change w.mem a=s.mem a
    have eq₁ : (rows*k+k*p)*q=rows*k*q+k*(p*q) := by ring
    have eq₂ : rows*k*q=rows*(k*q) := by ring
    rw [eq₁] at hLease
    rw [fB a hBase]
    change v.mem a=s.mem a
    rw [fR a (by omega)]
    change u.mem a=s.mem a
    exact fL a (by omega)

end WMI.PivotCache.CrossBlock


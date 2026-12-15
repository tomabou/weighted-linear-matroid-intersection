import WMI.PackedSlicePartial
import WMI.StepTransposeTail
import WMI.PivotPlaneTerm

/-! # Terminal slice with compact source strides
The last output packet is fixed to the *field* zero in its unused
lanes. This costs O(q) per output row, independent of word width.
No guard packet containing decoded input values is imposed.
-/
namespace WMI.Packed.Slice
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
open WMI.StepTranspose
variable {F : Type} [Zero F] {b q src select ss dst off L h p valid : ℕ}
  {s t : State b} {ids : ℕ → ℕ} {e : F ≃ Fin q}

def saveSlice : List Op := [.mov 206 205,.mov 207 202,.mov 208 203,.mov 209 193]

def tailBoot : List Op :=
  [.mov 195 232,.mov 196 233,.mov 197 234,.lit 234 1,.mov 232 207,.alu .mul 233 208 209,
   .alu .sub 238 208 234,.alu .add 241 183 184,.alu .mul 240 238 241,
   .alu .sub 240 210 240,.alu .mul 239 238 209,.alu .add 239 206 239]

def restoreSlice : List Op := [.mov 232 195,.mov 233 196,.mov 234 197]

def masked (e : F ≃ Fin q) : Cmd :=
  .seq (block saveSlice) (.seq gather (.seq (block tailBoot) (.seq (TailRows.code e) (block restoreSlice))))

def maskedCost (q h p : ℕ) := 4+(gatherCost q h p+(12+(TailRows.ticks q h+3)))

def zeroAfter (off total : ℕ) (f : Fin h → ℕ → F) : Fin h → ℕ → F :=
  fun i j => if j<off+total then f i j else 0

theorem interpret_tail (Q : PartialOutput e s dst off L h (p+1) (p*L+valid) f)
    (V : TailRows.TailView e s t (dst+p*q) ((p+1)*q) h valid L)
    (fr : Gather.RectFrame s t (dst+p*q) ((p+1)*q) h q)
    (fit : dst+h*((p+1)*q)≤2^b) :
    Output e t dst off L h (p+1) (zeroAfter off (p*L+valid) f) := by
  intro i j lane hl
  let pitch := (p+1)*q
  have hd : dst+h*pitch≤2^b := fit
  have hI := Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt i.isLt)
  have hJ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at hI hJ
  change j.val*q+q≤pitch at hJ
  by_cases last : j.val=p
  · have eq : dst+i.val*pitch+j.val*q=dst+p*q+i.val*pitch := by rw [last];omega
    change Enc (Image.codec e) t (word b (dst+i.val*pitch+j.val*q)) lane _
    rw [eq]
    by_cases hl' : lane.val<valid
    · have hv : j.val*L+lane.val<p*L+valid := by rw [last];omega
      have hu : off+j.val*L+lane.val<off+(p*L+valid) := by omega
      rw [zeroAfter,ite_eq_left hu]
      exact (V i.val i.isLt).1 lane hl' _ (by simpa only [pitch,← eq] using Q i j lane hl hv)
    · have hv : ¬ off+j.val*L+lane.val<off+(p*L+valid) := by rw [last];omega
      rw [zeroAfter,ite_eq_right hv]
      exact (V i.val i.isLt).2 lane (by omega) hl
  · have hj : j.val<p := by have := j.isLt;omega
    have hV : j.val*L+lane.val<p*L := Address.digit_lt hj hl
    have he : off+j.val*L+lane.val<off+(p*L+valid) := by omega
    rw [zeroAfter,ite_eq_left he]
    let x := dst+i.val*pitch+j.val*q
    have hx : x+q≤2^b := by unfold x;omega
    apply PlaneTerm.enc_keep e hx _ (Q i j lane hl (by omega))
    intro z lo hi
    apply fr
    intro k hk
    change z.val<dst+p*q+k*pitch ∨ dst+p*q+k*pitch+q≤z.val
    by_cases hki : k < i.val
    · have hy := Nat.mul_le_mul_right pitch (Nat.succ_le_of_lt hki)
      rw [Nat.succ_mul] at hy
      have pitch_eq : pitch=p*q+q := Nat.succ_mul _ _
      unfold x at lo
      exact Or.inr (by omega)
    · have hy := Nat.mul_le_mul_right pitch (Nat.le_of_not_gt hki)
      have hjp := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at hjp
      unfold x at hi
      exact Or.inl (by omega)

def MaskKeep (z : Reg) : Prop := z.val<182 ∨ (211≤z.val ∧ z.val<236)

theorem tailRows_keeps (z : Reg) (h : z.val<242) (h₀ : z≠232) (h₁ : z≠239) :
    Rows.saves z (TailRows.code e)=true := by
  simp [TailRows.code,TailRows.advance,block,Rows.saves,Rows.silent,
    Tail.saves e z (Or.inl h),h₀,h₁]

theorem saveSlice_keeps (z : Reg) (h : MaskKeep z) :
    Rows.saves z (block saveSlice)=true := by
  have ne (x : Reg) (hx : 206≤x.val ∧ x.val≤209) : z≠x := by
    intro eq; subst x; unfold MaskKeep at h;omega
  simp [saveSlice,block,Rows.saves,Rows.silent,
    ne 206 (by decide),ne 207 (by decide),ne 208 (by decide),ne 209 (by decide)]

theorem tailBoot_keeps (z : Reg) (h : MaskKeep z) (h₀ : z≠232) (h₁ : z≠233) (h₂ : z≠234) :
    Rows.saves z (block tailBoot)=true := by
  have ne (x : Reg) (hx : (195≤x.val ∧ x.val≤197) ∨ 238≤x.val) : z≠x := by
    intro eq; subst x; unfold MaskKeep at h;omega
  simp [tailBoot,block,Rows.saves,Rows.silent,h₀,h₁,h₂,
    ne 195 (by decide),ne 196 (by decide),ne 197 (by decide),ne 238 (by decide),
    ne 239 (by decide),ne 240 (by decide),ne 241 (by decide)]

theorem restoreSlice_keeps (z : Reg) (h₀ : z≠232) (h₁ : z≠233) (h₂ : z≠234) :
    Rows.saves z (block restoreSlice)=true := by
  simp [restoreSlice,block,Rows.saves,Rows.silent,h₀,h₁,h₂]

theorem masked_exec_saved {f : Fin h → ℕ → F}
    (A : GatherArgs s q src select ss dst off L h (p+1))
    (R : GatherRoom b q src select ss dst off L h (p+1) ids)
    (I : IndexCopy.Index s select h ids)
    (H : PartialSource e s src ss off L h (p+1) (p*L+valid) ids f)
    (c : s.reg 210=word b (p*L+valid)) (cFit : p*L+valid<2^b)
    (hlen : valid≤L) (extra : dst+p*q+h*((p+1)*q)≤2^b) :
    ∃ t, Exec (masked e) s (maskedCost q h (p+1)) t ∧ Gather.Outside s t dst (h*((p+1)*q)) ∧
      Output e t dst off L h (p+1) (zeroAfter off (p*L+valid) f) ∧
      (∀ z : Reg, MaskKeep z → t.reg z=s.reg z) := by
  let a := execute saveSlice s
  have aE : Exec (block saveSlice) s 4 a := block_exec _ _
  have aA : GatherArgs a q src select ss dst off L h (p+1) :=
    ⟨A.first,A.table,A.stride,A.left,A.packets,A.dest,A.qword,A.one,A.shift1,A.shift2⟩
  obtain ⟨v,ve,V,vF,vD⟩ := gather_exec aA R I
  have vO : PartialOutput e v dst off L h (p+1) (p*L+valid) f := gather_effect_partial R H vD
  have restore (z : Reg) (hz : 205<z.val) : v.reg z=a.reg z :=
    Rows.saved ve _ (gather_saves _ (Or.inr hz))
  have hD : v.reg 206=word b dst := (restore _ (by decide)).trans A.dest
  have hR : v.reg 207=word b h := (restore _ (by decide)).trans A.left
  have hP : v.reg 208=word b (p+1) := (restore _ (by decide)).trans A.packets
  have hQ : v.reg 209=word b q := (restore _ (by decide)).trans A.qword
  have hC : v.reg 210=word b (p*L+valid) := (restore _ (by decide)).trans c
  have hShift : Bin.eval .add (v.reg 183) (v.reg 184) = word b L := by
    rw [V.shift1,V.shift2,wAdd,show off+(L-off)=L by have := R.off;omega]
  have hLess : Bin.eval .sub (v.reg 208) (word b 1)=word b p := by
    rw [hP,wSub R.packetsFit (by omega)]
    rfl
  let w := execute tailBoot v
  have wE : Exec (block tailBoot) v 12 w := block_exec _ _
  have wA : TailRows.Args w (dst+p*q) ((p+1)*q) h valid L := by
    refine ⟨⟨?_,?_,hShift⟩,?_,hR,rfl⟩
    · change Bin.eval .add (v.reg 206)
        (Bin.eval .mul (Bin.eval .sub (v.reg 208) (word b 1)) (v.reg 209))=_
      rw [hD,hLess,hQ,wMul,wAdd]
    · change Bin.eval .sub (v.reg 210)
        (Bin.eval .mul (Bin.eval .sub (v.reg 208) (word b 1))
          (Bin.eval .add (v.reg 183) (v.reg 184)))=_
      rw [hC,hLess,hShift,wMul,wSub cFit (by omega)]
      congr 1
      omega
    · change Bin.eval .mul (v.reg 208) (v.reg 209)=_
      rw [hP,hQ,wMul]
  have wR : TailRows.Room b q (dst+p*q) ((p+1)*q) h valid L :=
    ⟨extra,by rw [Nat.succ_mul]; omega,R.rowsFit,hlen,R.lanes,
      Nat.zero_lt_of_lt R.off⟩
  obtain ⟨y,ye,yF,yD⟩ := TailRows.exec (e:=e) wA wR
  let t := execute restoreSlice y
  have tE : Exec (block restoreSlice) y 3 t := block_exec _ _
  have he := Exec.seq aE (.seq ve (.seq wE (.seq ye tE)))
  refine ⟨t,he,?_,interpret_tail (s:=w) (t:=y) vO yD yF R.bound,?_⟩
  · intro z hz
    change y.mem z=s.mem z
    have keep (i : ℕ) (hi : i<h) : z.val<dst+p*q+i*((p+1)*q) ∨
        dst+p*q+i*((p+1)*q)+q≤z.val := by
      have hm := Nat.mul_le_mul_right ((p+1)*q) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hm
      have eq : (p+1)*q=p*q+q := Nat.succ_mul _ _
      change z.val<dst ∨ dst+h*((p+1)*q)≤z.val at hz
      omega
    exact (yF z keep).trans (vF z hz)
  · intro z hz
    have av : v.reg z=s.reg z :=
      (Rows.saved ve _ (gather_saves _ (by unfold MaskKeep at hz;omega))).trans
        (Rows.saved aE _ (saveSlice_keeps _ hz))
    by_cases h₀ : z=232
    · subst z
      change y.reg 195=s.reg 232
      exact (Rows.saved ye 195 (tailRows_keeps _ (by decide) (by decide) (by decide))).trans av
    by_cases h₁ : z=233
    · subst z
      change y.reg 196=s.reg 233
      exact (Rows.saved ye 196 (tailRows_keeps _ (by decide) (by decide) (by decide))).trans av
    by_cases h₂ : z=234
    · subst z
      change y.reg 197=s.reg 234
      exact (Rows.saved ye 197 (tailRows_keeps _ (by decide) (by decide) (by decide))).trans av
    exact (Rows.saved tE _ (restoreSlice_keeps _ h₀ h₁ h₂)).trans
      ((Rows.saved ye _ (tailRows_keeps _ (by unfold MaskKeep at hz;omega) h₀
        (by intro eq;subst z;unfold MaskKeep at hz;omega))).trans
        ((Rows.saved wE _ (tailBoot_keeps _ hz h₀ h₁ h₂)).trans av))

theorem masked_exec {f : Fin h → ℕ → F}
    (A : GatherArgs s q src select ss dst off L h (p+1))
    (R : GatherRoom b q src select ss dst off L h (p+1) ids)
    (I : IndexCopy.Index s select h ids)
    (H : PartialSource e s src ss off L h (p+1) (p*L+valid) ids f)
    (c : s.reg 210=word b (p*L+valid)) (cFit : p*L+valid<2^b)
    (hlen : valid≤L) (extra : dst+p*q+h*((p+1)*q)≤2^b) :
    ∃ t, Exec (masked e) s (maskedCost q h (p+1)) t ∧ Gather.Outside s t dst (h*((p+1)*q)) ∧
      Output e t dst off L h (p+1) (zeroAfter off (p*L+valid) f) := by
  obtain ⟨t,he,hf,ho,_⟩ := masked_exec_saved A R I H c cFit hlen extra
  exact ⟨t,he,hf,ho⟩

end WMI.Packed.Slice


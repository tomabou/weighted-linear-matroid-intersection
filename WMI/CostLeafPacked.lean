import WMI.CostLeafMask

/-! Complete native one-row prefix basis over a resident packed matrix:
active nonzero support production, first survivor, counted ABI and
algebraic prefix guarantee. -/
namespace WMI.Cost.Leaf
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
open WMI.Cost.Merge (OrderedTape Frame Apart)
variable {F : Type} [Field F] {b q src base packets L n dst jbits : ℕ} {s : State b}

def PackedRow (e : F ≃ Fin q) (s : State b) (src packets L : ℕ)
    (M : Matrix (Fin 1) (Fin n) F) :=
  ∀ j<packets, ∀ lane : Fin b, lane.val<L → ∀ h : j*L+lane.val<n,
    Enc (Image.codec e) s (word b (src+j*q)) lane (M 0 ⟨j*L+lane.val,h⟩)

theorem support_packed (e : F ≃ Fin q) (M : Matrix (Fin 1) (Fin n) F)
    (H : PackedRow e s src packets L M) (hL : L≤b) {t : State b}
    (h : ∀ i<packets, t.mem (word b (base+i)) =
      WMI.GX.Net.Lane.Support.live (s.mem (word b (src+(e 0).val+i*q))) (Mask.low b (min L (n-i*L)))) :
    Support t base packets L n (fun j => M 0 j ≠ 0) := by
  intro j hj i hi
  let lane : Fin b := ⟨i,hi⟩
  have hl : i<min L (n-j*L) ↔ i<L ∧ j*L+i<n := by omega
  have hz : slot (Image.codec e) (word b (src+j*q)) 0 = word b (src+(e 0).val+j*q) := by
    unfold slot
    change Bin.eval .add (word b (src+j*q)) (word b (e 0).val) = _
    rw [wAdd]
    congr 1
    omega
  rw [h j hj,←hz]
  change WMI.GX.Bits.bit (WMI.GX.Net.Lane.Support.live
      (s.mem (slot (Image.codec e) (word b (src+j*q)) 0)) (Mask.low b (min L (n-j*L)))) lane = true ↔ _
  by_cases hv : i<min L (n-j*L)
  · obtain ⟨hla,hb⟩ := hl.mp hv
    rw [WMI.GX.Net.Lane.Support.from_field _ _ lane _ (H j hj lane hla hb),
      show WMI.GX.Bits.bit (Mask.low b (min L (n-j*L))) lane=true by
        rw [WMI.GX.Bits.bit,Mask.low_bit lane ((min_le_left _ _).trans hL)]
        exact decide_eq_true hv]
    exact ⟨fun h => ⟨hla,hb,h.2⟩,fun h => ⟨rfl,h.2.choose_spec⟩⟩
  · rw [WMI.GX.Net.Lane.Support.live_iff,WMI.GX.Bits.bit,Mask.low_bit lane ((min_le_left _ _).trans hL)]
    exact ⟨fun h => False.elim (hv (of_decide_eq_true h.1)),
      fun h => False.elim (hv (hl.mpr ⟨h.1,h.2.choose⟩))⟩

structure PackedArgs (s : State b) (src base packets L n dst jbits : ℕ) : Prop where
  src : s.reg 205 = word b src
  mask : s.reg 206 = word b base
  width : s.reg 207 = word b n
  packets : s.reg 208 = word b packets
  lanes : s.reg 209 = word b L
  out : s.reg 210 = word b dst
  half : (s.reg 216).val = 2^jbits

structure PackedRoom (e : F ≃ Fin q) (b src base packets L n dst jbits : ℕ) : Prop where
  mask : Mask.Room b (src+(e 0).val) base n packets q L
  enough : n≤packets*L
  pos : 0<L
  bits : 1<b
  half : 2^jbits<b
  cover : b≤2^jbits*2
  out : dst+2≤2^b

def prepare (e : F ≃ Fin q) : List Op :=
  [.lit 198 q,.lit 199 1,.lit 193 (e 0).val,.alu .add 193 205 193,
   .mov 194 206,.mov 195 208,.mov 196 209,.mov 197 207]

def restart : List Op := [.mov 90 206,.mov 91 208,.mov 1 216,.mov 211 206,.mov 212 209]

def packedCode (e : F ≃ Fin q) : Cmd :=
  .seq (block (prepare e)) (.seq Mask.code (.seq (block restart) code))

theorem Mask.saved (z : Reg) (h : 203 < z.val) :
    Rows.saves z Mask.code = true := by
  have ne (y : Reg) (hy : y.val ≤ 203) : z ≠ y := fun a => by rw [a] at h;omega
  simp [Mask.code,Mask.step,Mask.vreg,Mask.write,block,Rows.saves,Rows.silent,
    ne 193 (by decide),ne 194 (by decide),ne 195 (by decide),ne 197 (by decide),
    ne 200 (by decide),ne 201 (by decide),ne 202 (by decide),ne 203 (by decide)]

/-- Executes on the actual zero symbol in each packed packet. Base is
scratch support; dst is the counted output. The result frames
everything outside their two intervals. -/
theorem packed_exec (e : F ≃ Fin q) (M : Matrix (Fin 1) (Fin n) F)
    (A : PackedArgs s src base packets L n dst jbits)
    (R : PackedRoom e b src base packets L n dst jbits)
    (H : PackedRow e s src packets L M) :
    ∃ (t : State b) (k : ℕ) (S : Finset (Fin n)), ∃ tape : OrderedTape t dst S,
      Exec (packedCode e) s k t ∧ k≤22*packets+9*(jbits+1)+35 ∧
      (∀ a : Word b, (a.val<base ∨ base+packets≤a.val) → (a.val<dst ∨ dst+2≤a.val) →
        t.mem a=s.mem a) ∧ Basis (K := F) (col M) S ∧ Plan 0 M S ∧
      tape.indices.length = S.card ∧ S.card ≤ 1 := by
  let u := execute (prepare e) s
  have uMem : u.mem=s.mem := rfl
  have Au : Mask.Args u (src+(e 0).val) base n packets q L := by
    refine ⟨?_,A.mask,A.packets,A.lanes,A.width,rfl,rfl⟩
    change Bin.eval .add (s.reg 205) (word b (e 0).val) = _
    rw [A.src,wAdd]
  obtain ⟨v,k,hv,hk,hf,hh⟩ := Mask.execute_masks Au R.mask
  let w := execute restart v
  have keep (z : Reg) (hz : 203 < z.val) : v.reg z = s.reg z :=
    (Rows.saved hv z (Mask.saved z hz)).trans (by
      have ne (y : Reg) (hy : y.val≤203) : z≠y := fun he => by rw [he] at hz;omega
      simp [u,prepare,Op.exec,ne 193 (by decide),ne 194 (by decide),ne 195 (by decide),
        ne 196 (by decide),ne 197 (by decide),ne 198 (by decide),ne 199 (by decide)])
  have hbase : base+packets<2^b := R.mask.output
  have wA : Args w base packets L dst jbits := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change (v.reg 206).val=_
      rw [keep 206 (by decide),A.mask,word_exact (by omega)]
    · change (v.reg 208).val=_
      rw [keep 208 (by decide),A.packets,word_exact (by omega)]
    · exact (congrArg Fin.val (keep 216 (by decide))).trans A.half
    · exact (keep 210 (by decide)).trans A.out
    · exact (keep 206 (by decide)).trans A.mask
    · exact (keep 209 (by decide)).trans A.lanes
  have hw : w.mem=v.mem := rfl
  have hsupport : Support w base packets L n (fun i => M 0 i ≠ 0) :=
    support_packed e M H R.mask.lane (fun i hi => by rw [hw,hh i hi,uMem])
  obtain ⟨t,j,S,o,ht,hj,hT,hB,hP,hc,hC⟩ :=
    row_execution M wA hsupport R.pos R.mask.lane R.enough R.bits R.half R.cover R.out hbase R.mask.remain.le
  refine ⟨t,_,S,o,.seq (block_exec (prepare e) s) (.seq hv (.seq (block_exec restart v) ht)),
    by simp [prepare,restart];omega,?_,hB,hP,hc,hC⟩
  · intro a hM hD
    exact (hT a hD).trans ((congrFun hw a).trans ((hf a hM).trans (congrFun uMem a)))

end WMI.Cost.Leaf


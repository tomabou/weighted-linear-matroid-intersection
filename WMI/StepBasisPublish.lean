import WMI.StepBasisBoot
import WMI.CostReducedCopy

/-! Install the real priority-folded row maps at their final fixed addresses.
A constant copy moves the two contiguous r-word temporary tapes; the
packet tape is initialized by a real ascending iota and not preloaded. -/
namespace WMI.StepTranspose.BasisInstall.Boot
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Cost.WideOuter
open WMI.PivotCache
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Seed WMI.PivotCache.TwinDual
open WMI.Cost.Radix
set_option maxRecDepth 4096
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {s : State b}

def compactBoot : List Op :=
  [.mov 150 126,.mov 151 129,.lit 152 1,.alu .add 153 127 127,.lit 155 1]

def packetBoot : List Op :=
  [.lit 197 1,.alu .add 199 128 247,.alu .sub 199 199 197,.alu .shr 199 199 246,
   .alu .add 198 127 127,.alu .add 198 129 198]

def publish : Cmd := .seq (block compactBoot) (.seq ReducedCopy.code
  (.seq (block packetBoot) IndexCopy.iota))

def publishFee (H r n : ℕ) := 15+14*r+6*Rows.parts (cols r n) (2^H)

structure Pins (s : State b) (P : Engines e η g h) (r n H : ℕ) : Prop where
  map : s.reg 129=word b (ReverseMirror.Place.map P n)
  forward : s.reg 126=word b (temp P n+r)
  rows : s.reg 127=word b r
  cols : s.reg 128=word b (cols r n)
  depth : s.reg 246=word b H
  lanes : s.reg 247=word b (2^H)

theorem Pins.ready (x : Ready s P r n H) : Pins s P r n H :=
  ⟨x.map,x.forward,x.rows,x.cols,x.depth,x.lanes⟩

structure Space (P : Engines e η g h) (b r n H : ℕ) : Prop where
  low : ReverseMirror.Place.map P n+2*r≤temp P n+r
  fit : temp P n+3*r<2^b
  dimension : cols r n+2^H<2^b
  lanes : 2^H≤b
  ids : ReverseMirror.Place.packets P r n+Rows.parts (cols r n) (2^H)≤2^b

def Publication (P : Engines e η g h) (r n H : ℕ) (s : State b) (π : Fin r ≃ Fin r) : Prop :=
  Position.Forward s (ReverseMirror.Place.map P n) π ∧
  Position.Image s (ReverseMirror.Place.inverse P r n) π ∧
  IndexCopy.Index s (ReverseMirror.Place.packets P r n) (Rows.parts (cols r n) (2^H)) id

theorem publish_exec {π : Fin r ≃ Fin r}
    (S : Pins s P r n H) (R : Space P b r n H)
    (FW : Position.Forward s (temp P n+r) π)
    (IV : Position.Image s (temp P n+2*r) π) :
    ∃ t, Exec publish s (publishFee H r n) t ∧ Publication P r n H t π ∧
      t.reg 246=s.reg 246 ∧ t.reg 247=s.reg 247 ∧
      Load.Outside s t (ReverseMirror.Place.map P n) (2*r+Rows.parts (cols r n) (2^H)) := by
  let d := ReverseMirror.Place.map P n
  let f := temp P n+r
  let w := execute compactBoot s
  have wf : ReverseMirror.Place.packets P r n=d+2*r := rfl
  have wi : ReverseMirror.Place.inverse P r n=d+r := rfl
  have W : ReducedCopy.Args w f d 1 (2*r) := by
    refine ⟨S.forward,S.map,rfl,?_,rfl⟩
    change Bin.eval .add (s.reg 127) (s.reg 127)=_
    rw [S.rows,wAdd,Nat.two_mul]
  have M : ReducedCopy.Room b f d 1 (2*r) := by
    have top := R.fit
    have low := R.low
    refine ⟨?_,by omega,by omega,by decide,?_⟩
    · intro i hi;rw [Nat.mul_one];omega
    · intro i hi;rw [Nat.mul_one];exact .inr (low.trans (Nat.le_add_right _ _))
  obtain ⟨v,copy,keep,_,cells⟩ := ReducedCopy.copy W M
  have safe (j : Reg) (h : j.val<150 ∨ 155<j.val) : v.reg j=w.reg j := by
    have ne (x : Reg) (hx : 150≤x.val ∧ x.val≤155) : j≠x := by intro E;subst x;omega
    exact Rows.saved copy j (by
      simp [ReducedCopy.code,ReducedCopy.body,block,Rows.saves,Rows.silent,ne 150 (by decide),
        ne 151 (by decide),ne 153 (by decide),ne 154 (by decide)])
  let p := execute packetBoot v
  have compactSafe (j : Reg) (h : j=127 ∨ j=128 ∨ j=129 ∨ j=246 ∨ j=247) :
      w.reg j=s.reg j := by rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  have pd : p.reg 198=word b (ReverseMirror.Place.packets P r n) := by
    change Bin.eval .add (v.reg 129) (Bin.eval .add (v.reg 127) (v.reg 127))=_
    rw [safe 129 (by decide),safe 127 (by decide),compactSafe 129 (by decide),compactSafe 127 (by decide),S.map,S.rows,wAdd,wAdd]
    simp only [wf,Nat.two_mul,d]
  have pw : p.reg 199=word b (Rows.parts (cols r n) (2^H)) := by
    change Bin.eval .shr (Bin.eval .sub (Bin.eval .add (v.reg 128) (v.reg 247)) (word b 1)) (v.reg 246)=_
    have H'b := (Nat.lt_two_pow_self (n:=H)).trans_le R.lanes
    have hfit := R.dimension
    have hsub : 1≤cols r n+2^H := (Nat.two_pow_pos H).trans_le (Nat.le_add_left _ _)
    have h' : cols r n+2^H-1<2^b := by omega
    rw [safe 128 (by decide),safe 246 (by decide),safe 247 (by decide),
      compactSafe 128 (by decide),compactSafe 246 (by decide),compactSafe 247 (by decide),S.cols,S.depth,S.lanes,
      wAdd,wSub hfit hsub]
    change (if (word b H).val<b then word b ((word b (cols r n+2^H-1)).val >>> (word b H).val)
      else word b 0)=_
    rw [word_exact (H'b.trans Nat.lt_two_pow_self),word_exact h',ite_eq_left H'b,Nat.shiftRight_eq_div_pow]
    rfl
  have iN : Rows.parts (cols r n) (2^H)<2^b :=
    (Rows.parts_le (Nat.two_pow_pos H)).trans_lt ((Nat.le_add_right _ _).trans_lt R.dimension)
  obtain ⟨t,iota,tape,fr⟩ := IndexCopy.iota_exec pd pw iN R.ids
  have live (j : Reg) (h : 201<j.val) : t.reg j=v.reg j := by
    have ne (x : Reg) (hx : x.val≤201) : j≠x := by intro E;subst x;omega
    rw [Rows.saved iota j (by
      simp [IndexCopy.iota,IndexCopy.iotaStart,IndexCopy.iotaStep,block,Rows.saves,Rows.silent,
        ne 198 (by decide),ne 199 (by decide),ne 200 (by decide),ne 201 (by decide)])]
    exact Rows.saved (block_exec packetBoot v) j (by
      simp [packetBoot,block,Rows.saves,Rows.silent,ne 197 (by decide),ne 198 (by decide),ne 199 (by decide)])
  have content (i : ℕ) (hi : i<2*r) :
      t.mem (word b (d+i))=s.mem (word b (f+i)) := by
    have hd := M.dstFit
    rw [fr _ (.inl (by rw [wf,word_exact (by omega)];omega))]
    change v.mem (word b (d+i))=s.mem (word b (f+i))
    exact (cells i hi).trans (by rw [Nat.mul_one];rfl)
  refine ⟨t,?_,⟨?_,⟨by rw [wi];have := M.dstFit;omega,?_⟩,tape⟩,
    (live 246 (by decide)).trans ((safe 246 (by decide)).trans (compactSafe 246 (by decide))),
    (live 247 (by decide)).trans ((safe 247 (by decide)).trans (compactSafe 247 (by decide))),?_⟩
  · rw [show publishFee H r n=compactBoot.length+((1+7*(2*r))+(packetBoot.length+(3+6*Rows.parts (cols r n) (2^H)))) by
      unfold publishFee compactBoot packetBoot;simp;omega]
    exact .seq (block_exec _ _) (.seq copy (.seq (block_exec _ _) iota))
  · intro j
    exact (content j.val (by have := j.isLt;omega)).trans (FW j)
  · intro j
    rw [wi,show d+r+j.val=d+(r+j.val) by omega,content _ (by have := j.isLt;omega)]
    change s.mem (word b (temp P n+r+(r+j.val)))=_
    simpa only [Nat.add_assoc,Nat.two_mul] using IV.inverse j
  · intro z hz
    exact (fr z (by rw [wf];omega)).trans (keep z (by omega))

end WMI.StepTranspose.BasisInstall.Boot

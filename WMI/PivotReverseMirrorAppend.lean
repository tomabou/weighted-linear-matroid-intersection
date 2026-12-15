import WMI.PivotReverseMirror
import WMI.PivotReverseMirrorCopy
import WMI.PivotCrossReverseKeep

/-! The rank-one U factor is broadcast over all data lanes. Its frozen-row
copy is updated by reading the newest native U slot at selected original
basis rows, then storing only the new slot in each pitched mirror row. -/
namespace WMI.PivotCache.ReverseMirror
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] {b q r n H src dst rp k baseB : ℕ}
  {e : F ≃ Fin q} {C : Cache F r n} {s t : State b} {hb : 2^H≤b}
  {ρ : Equiv.Perm (Fin r)} {o : Outer F r n}

structure UpdatePorts (s : State b) (src dst rp r k : ℕ) : Prop where
  native : s.reg 237=word b src
  mirror : s.reg 238=word b dst
  table : s.reg 239=word b rp
  rank : s.reg 240=word b r
  index : s.reg 245=word b k

def setUpdate (q : ℕ) : List Op :=
  [.lit 229 q,.alu .mul 232 245 229,.mov 231 239,.alu .add 233 237 232,
    .alu .add 232 238 232,.mov 234 240,.lit 235 1,.alu .add 235 240 235,
    .alu .mul 235 235 229,.mov 236 235]

def appendCode (q : ℕ) := Cmd.seq (block (setUpdate q)) (Pitched.code q)

def appendTicks (q r : ℕ) := 11+(12+7*q)*r

theorem update_args (A : UpdatePorts s src dst rp r k) :
    let v := execute (setUpdate q) s
    Pitched.Args v (src+k*q) (dst+k*q) (Start.leftStride q r) (Start.leftStride q r) rp r := by
  intro v
  have X : Bin.eval .mul (s.reg 245) (word b q)=word b (k*q) := by rw [A.index,wMul]
  have Y : v.reg 235=word b (Start.leftStride q r) := by
    change Bin.eval .mul (Bin.eval .add (s.reg 240) (word b 1)) (word b q)=_
    rw [A.rank,wAdd,wMul]
    rfl
  refine ⟨A.table,?_,?_,A.rank,Y,Y⟩
  · change Bin.eval .add (s.reg 238) (Bin.eval .mul (s.reg 245) (word b q))=_
    rw [A.mirror,X,wAdd]
  · change Bin.eval .add (s.reg 237) (Bin.eval .mul (s.reg 245) (word b q))=_
    rw [A.native,X,wAdd]

theorem forward_index (I : Position.Forward s rp ρ) :
    IndexCopy.Index s rp r (PriorityRows.ids ρ) := by
  intro i hi
  simpa only [PriorityRows.ids,dite_eq_left hi] using I ⟨i,hi⟩

omit [Field F] in
private theorem term_old (C : Cache F r n) (o : Outer F r n)
    (j : Fin (C.push o).history.length) (h : j.val<C.history.length) (i : Fin r) :
    (C.push o).left i j=C.left i ⟨j.val,h⟩ := by
  have lt : j.val<(C.history++[o]).length := j.isLt
  change ((C.history++[o])[j.val]'lt).u i=C.history[j.val].u i
  rw [List.getElem_append_left h]

omit [Field F] in
private theorem term_new (C : Cache F r n) (o : Outer F r n)
    (j : Fin (C.push o).history.length) (h : j.val=C.history.length) (i : Fin r) :
    (C.push o).left i j=o.u i := by
  have lt : j.val<(C.history++[o]).length := j.isLt
  change ((C.history++[o])[j.val]'lt).u i=o.u i
  rw [List.getElem_append_right (by omega)]
  simp only [show j.val-C.history.length=0 by omega,List.getElem_singleton]

def NativeTerm (e : F ≃ Fin q) (s : State b) (base H k : ℕ) (v : Fin r→F) : Prop :=
  ∀ (i : Fin r) (l : Fin b), l.val<2^H →
    Enc (Packed.Image.codec e) s (word b (base+i.val*Start.leftStride q r+k*q)) l (v i)

omit [Field F] in
theorem append_exec (A : UpdatePorts s src dst rp r C.history.length)
    (o : Outer F r n) (cap : C.history.length≤r)
    (R : Pitched.Room b q (src+C.history.length*q) (dst+C.history.length*q)
      (Start.leftStride q r) (Start.leftStride q r) rp r (PriorityRows.ids ρ))
    (I : Position.Forward s rp ρ) (old : Broadcast e ρ C s dst H)
    (fresh : NativeTerm e s src H C.history.length o.u) :
    ∃ t, Exec (appendCode q) s (appendTicks q r) t ∧ Broadcast e ρ (C.push o) t dst H ∧
      Gather.RectFrame s t (dst+C.history.length*q) (Start.leftStride q r) r q := by
  let v := execute (setUpdate q) s
  let k := C.history.length
  let ds := Start.leftStride q r
  have vA := update_args (q:=q) A
  have fwd : Position.Forward v rp ρ := I
  obtain ⟨t,Z,fr,eq⟩ := Pitched.exec vA R (forward_index fwd)
  have go : Exec (appendCode q) s (appendTicks q r) t := by
    rw [show appendTicks q r=10+Pitched.ticks q r by unfold appendTicks Pitched.ticks;omega]
    exact .seq (block_exec _ _) Z
  have frame : Gather.RectFrame s t (dst+k*q) ds r q := fr
  refine ⟨t,go,?_,frame⟩
  intro i j l hl
  have hj : j.val<k+1 := by simpa [k,Cache.push] using j.isLt
  by_cases same : j.val=k
  · intro a
    have old := fresh (ρ i) l hl a
    rw [hit,RowMajor.slot_word,term_new C o j same,same]
    rw [show dst+i.val*ds+k*q+(e a).val=dst+k*q+i.val*ds+(e a).val by ring]
    rw [eq i.val i.isLt (e a).val (e a).isLt]
    have id : PriorityRows.ids ρ i.val=(ρ i).val := by simp [PriorityRows.ids,i.isLt]
    rw [id,show src+k*q+(ρ i).val*ds+(e a).val=src+(ρ i).val*ds+k*q+(e a).val by ring]
    have mem : (execute (setUpdate q) s).mem=s.mem := rfl
    rw [mem]
    simpa only [hit,RowMajor.slot_word] using old
  · have less : j.val<k := by omega
    rw [term_old C o j less]
    apply PlaneTerm.enc_keep e ?_ ?_ (old i ⟨j.val,less⟩ l hl)
    · have h0 := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h0
      have h1 := Nat.mul_le_mul_right q (show j.val+1≤r+1 by omega)
      have fit := R.fit
      change dst+k*q+r*ds≤2^b at fit
      rw [Nat.succ_mul] at h1
      change j.val*q+q≤ds at h1
      change dst+i.val*ds+j.val*q+q≤2^b
      omega
    · intro a lo hi
      apply frame
      intro h jh
      change dst+i.val*ds+j.val*q≤a.val at lo
      change a.val<dst+i.val*ds+j.val*q+q at hi
      have f₀ : k*q+q≤ds := by
        have f := Nat.mul_le_mul_right q (Nat.succ_le_succ cap)
        rw [Nat.succ_mul] at f
        exact f
      have f₁ : j.val*q+q≤k*q := by
        have f := Nat.mul_le_mul_right q (Nat.succ_le_of_lt less)
        rwa [Nat.succ_mul] at f
      rcases lt_or_ge h i.val with old | new
      · have ht := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt old)
        rw [Nat.succ_mul] at ht
        exact Or.inr (by omega)
      · have ht := Nat.mul_le_mul_right ds new
        exact Or.inl (by omega)

theorem keep_base (B : CrossBlock.BaseTranspose e (CrossBlock.permuteAxes ρ (Equiv.refl _) C) s baseB
      (2^H) (Nat.two_pow_pos H) hb) (fit : baseB+n*Rows.stride r q (2^H)≤2^b)
    (F : ∀ a : Word b, baseB≤a.val → a.val<baseB+n*Rows.stride r q (2^H) → t.mem a=s.mem a) :
    CrossBlock.BaseTranspose e (CrossBlock.permuteAxes ρ (Equiv.refl _) (C.push o)) t baseB
      (2^H) (Nat.two_pow_pos H) hb :=
  CrossBlock.BaseTranspose.keep B fit F

theorem image_append (A : UpdatePorts s src dst rp r C.history.length)
    (o : Outer F r n) (cap : C.history.length≤r)
    (R : Pitched.Room b q (src+C.history.length*q) (dst+C.history.length*q)
      (Start.leftStride q r) (Start.leftStride q r) rp r (PriorityRows.ids ρ))
    (I : Position.Forward s rp ρ) (old : Image e ρ C s dst baseB H hb)
    (fresh : NativeTerm e s src H C.history.length o.u)
    (F : baseB+n*Rows.stride r q (2^H)≤2^b)
    (sep : baseB+n*Rows.stride r q (2^H)≤dst ∨
      dst+C.history.length*q+r*Start.leftStride q r≤baseB) :
    ∃ t, Exec (appendCode q) s (appendTicks q r) t ∧ Image e ρ (C.push o) t dst baseB H hb ∧
      Gather.RectFrame s t (dst+C.history.length*q) (Start.leftStride q r) r q := by
  obtain ⟨t,E,A,frame⟩ := append_exec A o cap R I old.u fresh
  refine ⟨t,E,⟨A,keep_base old.base F ?_⟩,frame⟩
  intro a lo hi
  apply frame
  intro i il
  have x := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt il)
  rw [Nat.succ_mul] at x
  have y := R.stride
  omega

theorem append_rate (hr : 0<r) : appendTicks q r+1≤(24+7*q)*r := by
  unfold appendTicks
  rw [show (24+7*q)*r=12*r+(12+7*q)*r by ring]
  have h := Nat.le_mul_of_pos_right 12 hr
  omega

end WMI.PivotCache.ReverseMirror

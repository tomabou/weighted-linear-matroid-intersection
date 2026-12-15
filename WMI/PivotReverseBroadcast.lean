import WMI.PivotGather

/-! A selected lane of a packed field entry can be broadcast wordwise.
No decoding to an integer field symbol, field ROM, or other columns are used. -/
namespace WMI.PivotCache.ReverseBroadcast
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} {b q p d : ℕ} {s t : State b} {i l : Fin b} {e : F ≃ Fin q}

def body : List Op :=
  [.load 156 150,.alu .shr 156 156 153,.alu .band 156 156 154,
   .alu .sub 156 155 156,.store 151 156,.alu .add 150 150 154,
   .alu .add 151 151 154,.alu .sub 152 152 154]
def code : Cmd := .loop 152 (block body)

structure Ready (s : State b) (p d q : ℕ) (i : Fin b) : Prop where
  src : s.reg 150=word b p
  dst : s.reg 151=word b d
  left : s.reg 152=word b q
  lane : s.reg 153=word b i.val
  one : s.reg 154=word b 1
  zero : s.reg 155=word b 0

def blast (x : Word b) (i : Fin b) : Word b :=
  Bin.eval .sub (word b 0) (Bin.eval .band (Bin.eval .shr x (word b i.val)) (word b 1))

theorem blast_bit (x : Word b) (i l : Fin b) :
    (blast x i).val.testBit l.val=x.val.testBit i.val := by
  have hpow : b<2^b := Nat.lt_two_pow_self
  have h₁ : 1<2^b := by have := i.isLt;omega
  have sm : x.val >>> i.val<2^b := (Nat.shiftRight_le _ _).trans_lt x.isLt
  have mod : (x.val >>> i.val)%2=(x.val.testBit i.val).toNat := by
    have h := Nat.testBit_shiftRight (i:=i.val) (j:=0) x.val
    rw [Nat.add_zero,Nat.testBit_zero] at h
    rw [← h]
    rcases Nat.mod_two_eq_zero_or_one (x.val >>> i.val) with H|H <;> simp [H]
  have shp : Bin.eval .shr x (word b i.val)=word b (x.val >>> i.val) := by
    rw [Bin.eval,word_exact (i.isLt.trans hpow),ite_eq_left i.isLt]
  have hband :
      Bin.eval .band (word b (x.val >>> i.val)) (word b 1)=word b (x.val.testBit i.val).toNat := by
    rw [Bin.eval,word_exact sm,word_exact h₁,Nat.and_comm,Nat.one_and_eq_mod_two,mod]
  unfold blast
  rw [shp,hband]
  cases h : x.val.testBit i.val
  · change (word b (0+2^b-0)).val.testBit l.val=false
    simp [word_val]
  · change (word b (0+2^b-(word b 1).val)).val.testBit l.val=true
    rw [word_exact h₁,Nat.zero_add,word_exact (by omega),Nat.testBit_two_pow_sub_one]
    simp [l.isLt]

theorem saves (z : Reg) (h : z.val<150 ∨ 152<z.val) (h' : z≠156) :
    Rows.saves z code=true := by
  have ne (r : Reg) (hr : 150≤r.val ∧ r.val≤152) : z≠r := by intro eq;subst z;omega
  simp [code,body,block,Rows.saves,Rows.silent,ne 150 (by decide),ne 151 (by decide),ne 152 (by decide),h']

theorem raw_exec (H : Ready s p d q i) (hq : q<2^b) (hs : p+q≤d)
    (hf : d+q≤2^b) :
    ∃ t, Exec code s (1+10*q) t ∧ Ready t (p+q) (d+q) 0 i ∧
      Gather.Outside s t d q ∧
      ∀ h<q, t.mem (word b (d+h))=blast (s.mem (word b (p+h))) i := by
  induction q generalizing s p d with
  | zero => exact ⟨s,.stop H.left,H,fun _ _=>rfl,fun j hj=>False.elim (Nat.not_lt_zero _ hj)⟩
  | succ q ih =>
    let u := execute body s
    have hm : u.mem=(s.write (word b d) (blast (s.mem (word b p)) i)).mem := by
      unfold blast
      rw [← H.src,← H.dst,← H.lane,← H.zero,← H.one]
      rfl
    have U : Ready u (p+1) (d+1) q i := by
      refine ⟨?_,?_,?_,H.lane,H.one,H.zero⟩
      · change Bin.eval .add (s.reg 150) (s.reg 154)=_
        rw [H.src,H.one,wAdd]
      · change Bin.eval .add (s.reg 151) (s.reg 154)=_
        rw [H.dst,H.one,wAdd]
      · change Bin.eval .sub (s.reg 152) (s.reg 154)=_
        rw [H.left,H.one,wSub hq (by omega)]
        rfl
    obtain ⟨t,run,fin,fr,dat⟩ := ih U (by omega) (by omega) (by omega)
    have ex : Exec code s (1+10*(q+1)) t := by
      rw [show 1+10*(q+1)=1+body.length+1+(1+10*q) by simp [body];omega]
      exact .more (H.left ▸ wNonzero hq (by omega)) (block_exec _ _) run
    have exAddr := word_exact (b:=b) (show d<2^b by omega)
    refine ⟨t,ex,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using fin,?_,?_⟩
    · intro a ha
      rw [fr a (by omega),hm,State.write_ne]
      intro eq
      subst a
      rw [exAddr] at ha
      omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [fr _ (Or.inl (by rw [exAddr];omega)),hm,State.write_eq]
      | succ j =>
        have exP := word_exact (b:=b) (show p+1+j<2^b by omega)
        have ne : word b (p+1+j)≠word b d := by
          intro eq
          have a := congrArg Fin.val eq
          rw [exP,exAddr] at a
          omega
        rw [show d+(j+1)=d+1+j by omega,dat j (by omega),hm,State.write_ne _ _ ne,
          show p+(j+1)=p+1+j by omega]

theorem cell_exec (H : Ready s p d q i) (hq : q<2^b) (hs : p+q≤d)
    (hf : d+q≤2^b) {x : F}
    (input : Enc (Image.codec e) s (word b p) i x) :
    ∃ t, Exec code s (1+10*q) t ∧ Ready t (p+q) (d+q) 0 i ∧
      Gather.Outside s t d q ∧ ∀ l : Fin b, Enc (Image.codec e) t (word b d) l x := by
  obtain ⟨t,run,done,fr,raw⟩ := raw_exec H hq hs hf
  refine ⟨t,run,done,fr,?_⟩
  intro l a
  unfold hit slot
  change (t.mem (Bin.eval .add (word b d) (word b (e a).val))).val.testBit l.val=true ↔ _
  rw [wAdd,raw _ (e a).isLt,blast_bit]
  have h := input a
  unfold hit slot at h
  rw [wAdd] at h
  exact h

end WMI.PivotCache.ReverseBroadcast

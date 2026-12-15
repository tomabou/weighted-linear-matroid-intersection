import WMI.CostReducedInitData
import WMI.CostReducedCopy

/-! Final reduced output marshal reuses the low left basis, so only the
counted label tape is copied. The old profile may lie arbitrarily high;
no post-profile gap or nonempty retained set is assumed. The compact
matrices are no longer live at this terminal point. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cold WMI.Cost.Wide
noncomputable section
variable {F : Type} [Field F] {b r n P : ℕ} {s t : State b}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def lowProfile (r : ℕ) := r+1
def lowBasis (r k : ℕ) := Slots.base r k+8*r

def marshalSetup : List Op :=
  [.lit 155 1,.mov 150 191,.load 153 191,.alu .add 153 153 155,
   .lit 157 0,.load 151 157,.alu .add 151 151 155,.mov 156 151,.mov 152 155]
def marshalFinish : List Op := Slots.setup ++ [.mov 191 156,.mov 193 172]
def marshal : Cmd := .seq (block marshalSetup) (.seq ReducedCopy.code (block marshalFinish))
def marshalTicks (k : ℕ) := 7*k+42

structure Terminal (s : State b) (P : ℕ) (lab : Fin keep.card ≃ Kept keep)
    (p : Fin r → Kept keep ⊕ Fin r) : Prop where
  rank : s.mem (word b 0)=word b r
  width : s.mem (word b 1)=word b keep.card
  load : s.reg 191=word b P
  count : s.mem (word b P)=word b keep.card
  profile : ∀ j : Fin keep.card, s.mem (word b (Gather.selected P j.val))=
    word b ((WideImage.label lab j).val)
  basis : ∀ j : Fin r, Transfer.pl s r keep.card j.val=number lab (p j)

omit [Field F] in
theorem marshal_exec {p : Fin r → Kept keep ⊕ Fin r} (T : Terminal s P lab p)
    (hr : 0<r) (pad : lowProfile r+1+keep.card≤P) (fits : P+1+keep.card≤2^b)
    (workFit : Slots.base r keep.card+10*r<2^b) :
    ∃ t, Exec marshal s (marshalTicks keep.card) t ∧
      LiftOutput.Input t (lowProfile r) (lowBasis r keep.card) (WideImage.label lab) (WideImage.basis lab p) ∧
      LiftOutput.Room b r keep.card (lowProfile r) (lowBasis r keep.card) := by
  let u := execute marshalSetup s
  have hh : u.reg 151=word b (lowProfile r) := by
    change Bin.eval .add (s.mem (word b 0)) (word b 1)=_
    rw [T.rank,wAdd];rfl
  have hn : u.reg 153=word b (keep.card+1) := by
    change Bin.eval .add (s.mem (s.reg 191)) (word b 1)=_
    rw [T.load,T.count,wAdd]
  have A : ReducedCopy.Args u P (lowProfile r) 1 (keep.card+1) :=
    ⟨T.load,hh,rfl,hn,rfl⟩
  have pF : P+(keep.card+1)*1≤2^b := by simp only [Nat.mul_one];omega
  have nF : keep.card+1<2^b := by unfold lowProfile at pad;omega
  obtain ⟨v,E,Fv,_,vals⟩ := ReducedCopy.copy A
    ⟨fun j hj => by simp only [Nat.mul_one];omega,
      by unfold lowProfile at pad ⊢;omega,nF,by decide,
      fun j _ => .inr (by simp only [Nat.mul_one];omega)⟩
  have below (j : ℕ) (hj : j<lowProfile r) : v.mem (word b j)=s.mem (word b j) := by
    rw [Fv _ (.inl (by rw [word_exact (by unfold lowProfile at pad hj;omega)];exact hj))]
    rfl
  have h₀ : v.mem (word b 0)=word b r := (below 0 (by unfold lowProfile;omega)).trans T.rank
  have h₁ : v.mem (word b 1)=word b keep.card := (below 1 (by unfold lowProfile;omega)).trans T.width
  let t := execute marshalFinish v
  have setup := (Slots.begin_pass h₀ h₁).ready.weight
  have S : t.reg 193=word b (lowBasis r keep.card) := by
    change (execute Slots.setup v).reg 172=_
    exact setup
  have vp : v.reg 156=word b (lowProfile r) := by
    have G : WMI.Packed.Rows.saves 156 ReducedCopy.code=true := by decide
    exact (Rows.saved E 156 G).trans hh
  have P' : t.reg 191=word b (lowProfile r) := by
    change v.reg 156=_
    exact vp
  have tm : t.mem=v.mem := rfl
  have lowSpace : lowProfile r+1+keep.card≤lowBasis r keep.card := by
    unfold lowProfile lowBasis Slots.base scratch Cold.right Cold.left
    omega
  have liftRoom : LiftOutput.Room b r keep.card (lowProfile r) (lowBasis r keep.card) := by
    refine ⟨by unfold lowProfile;omega,lowSpace,?_⟩
    unfold lowBasis
    omega
  have count : t.mem (word b (lowProfile r))=word b keep.card := by
    rw [tm,← Nat.add_zero (lowProfile r),vals 0 (by omega)]
    exact T.count
  have labels (j : Fin keep.card) :
      t.mem (word b (Gather.selected (lowProfile r) j.val))=word b ((WideImage.label lab j).val) := by
    rw [tm,show Gather.selected (lowProfile r) j.val=lowProfile r+(j.val+1) by unfold Gather.selected;omega,
      vals (j.val+1) (by have := j.isLt;omega)]
    have V := T.profile j
    unfold Gather.selected at V
    change s.mem (word b (P+(j.val+1)*1))=_
    simpa only [Nat.mul_one,Nat.add_assoc,Nat.add_comm 1] using V
  have basis (j : Fin r) :
      t.mem (word b (lowBasis r keep.card+j.val))=word b (Prepare.idx (WideImage.basis lab p j)) := by
    rw [tm,Fv _ (.inr (by rw [word_exact (by have := j.isLt;have := liftRoom.fit;omega)];omega))]
    change s.mem (word b (lowBasis r keep.card+j.val))=word b (number lab (p j))
    apply Fin.ext
    have V : (s.mem (word b (lowBasis r keep.card+j.val))).val=number lab (p j) := T.basis j
    rw [V,word_exact ((number_lt (lab:=lab) (p j)).trans (by
      have := liftRoom.fit
      unfold lowBasis Slots.base at *
      omega))]
  have codeRun : Exec marshal s _ t := .seq (block_exec _ _) (.seq E (block_exec _ _))
  have run : Exec marshal s (marshalTicks keep.card) t := by
    have A : marshalSetup.length=9 := rfl
    have B : marshalFinish.length=25 := rfl
    rw [A,B] at codeRun
    convert codeRun using 1
    unfold marshalTicks
    omega
  exact ⟨t,run,⟨P',S,h₀,count,labels,basis⟩,liftRoom⟩

omit [Field F] in
theorem profile_sep (hk : keep.card≤n)
    (orig : scratch r n+n+r≤P) :
    lowProfile r+1+keep.card≤P := by
  unfold lowProfile scratch Cold.right Cold.left at *
  omega

end
end WMI.Cost.WideOuter.Reduced


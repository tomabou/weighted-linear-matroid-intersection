import WMI.CostWideLocated
import WMI.PackedWalk
import WMI.CostMerge

/-! Physical disjoint compaction from interleaved retained records. The
source step is live, while the destination is contiguous. This is used
for rows and prepared objective words, not for scientific assumptions. -/
namespace WMI.Cost.WideOuter.ReducedCopy
open WMI.RAM WMI.Packed.Walk
open WMI.Cost.Merge (Frame)
variable {b src dst stride n : ℕ} {s : State b}

def body : List Op :=
  [.load 154 150,.store 151 154,.alu .add 150 150 152,
    .alu .add 151 151 155,.alu .sub 153 153 155]
def code : Cmd := .loop 153 (block body)

structure Args (s : State b) (src dst stride n : ℕ) : Prop where
  source : s.reg 150=word b src
  target : s.reg 151=word b dst
  stride : s.reg 152=word b stride
  count : s.reg 153=word b n
  one : s.reg 155=word b 1

structure Room (b src dst stride n : ℕ) : Prop where
  srcFit : ∀ j<n, src+j*stride<2^b
  dstFit : dst+n≤2^b
  nfit : n<2^b
  positive : 0<stride
  apart : ∀ j<n, src+j*stride<dst ∨ dst+n≤src+j*stride

theorem copy (A : Args s src dst stride n) (R : Room b src dst stride n) :
    ∃ t, Exec code s (1+7*n) t ∧ Frame s t dst n ∧
      Args t (src+n*stride) (dst+n) stride 0 ∧
      ∀ j<n, t.mem (word b (dst+j))=s.mem (word b (src+j*stride)) := by
  induction n generalizing src dst s with
  | zero =>
    exact ⟨s,.stop A.count,fun _ _ => rfl,by simpa using A,fun _ hn => False.elim (Nat.not_lt_zero _ hn)⟩
  | succ n ih =>
    let u := execute body s
    have srcF := R.srcFit
    have dstF := R.dstFit
    have apart := R.apart
    have count := R.nfit
    have sp := R.positive

    have hm : u.mem=(s.write (word b dst) (s.mem (word b src))).mem := by
      change (s.write (s.reg 151) (s.mem (s.reg 150))).mem = _
      rw [A.source,A.target]
    have uA : Args u (src+stride) (dst+1) stride n := by
      refine ⟨?_,?_,A.stride,?_,A.one⟩
      · change Bin.eval .add (s.reg 150) (s.reg 152)=_
        rw [A.source,A.stride,wAdd]
      · change Bin.eval .add (s.reg 151) (s.reg 155)=_
        rw [A.target,A.one,wAdd]
      · change Bin.eval .sub (s.reg 153) (s.reg 155)=_
        rw [A.count,A.one,wSub count (by omega)]
        rfl
    have nextAddr (j : ℕ) : src+stride+j*stride=src+(j+1)*stride := by rw [Nat.add_mul,Nat.one_mul]; omega
    have U : Room b (src+stride) (dst+1) stride n := by
      refine ⟨?_,by omega,by omega,sp,?_⟩
      · intro j hj
        rw [nextAddr]
        exact srcF _ (by omega)
      · intro j hj
        rw [nextAddr]
        have h := apart (j+1) (by omega)
        omega
    obtain ⟨t,hE,hF,ht,hC⟩ := ih uA U
    have clocks : 1+7*(n+1)=1+body.length+1+(1+7*n) := by simp [body];omega
    refine ⟨t,clocks.symm ▸ Exec.more (A.count ▸ wNonzero count (by omega)) (block_exec _ _) hE,
      ?_,?_,?_⟩
    · intro a ha
      have hne : a≠word b dst := by intro E; rw [E,word_exact (by omega)] at ha;omega
      rw [hF _ (by omega),hm,State.write_ne _ _ hne]
    · simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm stride,Nat.add_comm 1] using ht
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero]
        rw [hF _ (.inl (by rw [word_exact (by omega)];omega)),hm,State.write_eq]
      | succ j =>
        rw [show dst+j.succ=dst+1+j by omega,hC j (by omega),
          Nat.succ_mul,show src+(j*stride+stride)=src+stride+j*stride by omega]
        rw [hm,State.write_ne]
        intro E
        have hd := congrArg Fin.val E
        have H₁ := srcF (j+1) (by omega)
        have H₂ := apart (j+1) (by omega)
        rw [←nextAddr] at H₁ H₂
        rw [word_exact (by omega : dst<2^b),word_exact H₁] at hd
        omega

end WMI.Cost.WideOuter.ReducedCopy

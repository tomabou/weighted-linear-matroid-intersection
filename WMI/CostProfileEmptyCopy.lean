import WMI.CostProfileSchur

/-! Empty selected tape fast path: copy the packed bottom half to the
right image, bypassing all small scalar inverse and multiplication. -/
namespace WMI.Cost.ProfileDriver.Empty
open WMI.RAM WMI.Packed WMI.Packed.Walk
open WMI.Cost.Merge (Frame)
variable {b src dst k : ℕ} {s : State b}

structure CopyArgs (s : State b) (src dst k : ℕ) : Prop where
  src : s.reg 161=word b src
  dst : s.reg 162=word b dst
  count : s.reg 164=word b k
  one : s.reg 165=word b 1

def step : List Op :=
  [.load 163 161,.store 162 163,.alu .add 161 161 165,.alu .add 162 162 165,
   .alu .sub 164 164 165]
def loop := Cmd.loop 164 (block step)
def init : List Op := [.lit 165 1,.alu .mul 164 176 177,.alu .add 161 174 164,.mov 162 171]
def code := Cmd.seq (block init) loop

theorem copy_exec (A : CopyArgs s src dst k) (hApart : src+k≤dst)
    (hfit : dst+k<2^b) :
    ∃ t, Exec loop s (7*k+1) t ∧ Frame s t dst k ∧
      ∀ j<k, t.mem (word b (dst+j))=s.mem (word b (src+j)) := by
  induction k generalizing s src dst with
  | zero =>
    exact ⟨s,.stop A.count,fun _ _ => rfl,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    let u := execute step s
    have uM : u.mem=(s.write (word b dst) (s.mem (word b src))).mem := by
      change (s.write (s.reg 162) (s.mem (s.reg 161))).mem=_
      rw [A.src,A.dst]
    have uF : Frame s u dst 1 := by
      intro z hz
      rw [uM,State.write_ne]
      intro he
      rw [he,word_exact (by omega)] at hz
      omega
    have Bu : CopyArgs u (src+1) (dst+1) k := by
      refine ⟨?_,?_,?_,A.one⟩
      · change Bin.eval .add (s.reg 161) (s.reg 165) = _
        rw [A.src,A.one,wAdd]
      · change Bin.eval .add (s.reg 162) (s.reg 165) = _
        rw [A.dst,A.one,wAdd]
      · change Bin.eval .sub (s.reg 164) (s.reg 165) = _
        rw [A.count,A.one,wSub (by omega : k+1<2^b) (show 1≤k+1 by omega)]
        rfl
    obtain ⟨t,hT,tF,hcopy⟩ := ih Bu (by omega) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [show 7*(k+1)+1 = 1+step.length+1+(7*k+1) by simp [step];omega]
      exact .more (A.count ▸ wNonzero (by omega) (by omega)) (block_exec step s) hT
    · intro a ha
      exact (tF a (by omega)).trans (uF a (by omega))
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [tF _ (.inl (by rw [word_exact (by omega)];omega)),uM,State.write_eq]
      | succ j =>
        rw [show dst+j.succ=dst+1+j by omega,hcopy j (by omega),show src+j.succ=src+1+j by omega]
        apply uF
        rw [word_exact (by omega)]
        omega

theorem saved (z : Reg) (hw : z.val<161 ∨ 165<z.val) :
    Rows.saves z code = true := by
  have ne (a : Reg) (ha : 161≤a.val ∧ a.val≤165) : z≠a := fun he => by rw [he] at hw;omega
  simp [code,init,loop,step,block,Rows.saves,Rows.silent,
    ne 161 (by decide),ne 162 (by decide),ne 163 (by decide),
    ne 164 (by decide),ne 165 (by decide)]

end WMI.Cost.ProfileDriver.Empty


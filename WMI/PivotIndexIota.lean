import WMI.PivotIndexLine

/-! # Caller-visible identity lists have a real linear boot cost -/
namespace WMI.PivotCache.IndexCopy
open WMI.RAM WMI.Packed.Walk
variable {b p n v : ℕ} {s t : State b}

def iotaStart : List Op := [.lit 200 0,.lit 201 1]

def iotaStep : List Op :=
  [.store 198 200,.alu .add 198 198 201,.alu .add 200 200 201,.alu .sub 199 199 201]

def iota : Cmd := .seq (block iotaStart) (.loop 199 (block iotaStep))

structure IotaArgs (s : State b) (p n v : ℕ) : Prop where
  ptr : s.reg 198=word b p
  left : s.reg 199=word b n
  value : s.reg 200=word b v
  one : s.reg 201=word b 1

private theorem sketch (A : IotaArgs s p n v) (h₀ : n<2^b) (h₁ : p+n≤2^b) :
    ∃ t, Exec (.loop 199 (block iotaStep)) s (1+6*n) t ∧
      Index t p n (fun j => v+j) ∧ Gather.Outside s t p n := by
  induction n generalizing s p v with
  | zero =>
    exact ⟨s,.stop A.left,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ => rfl⟩
  | succ n ih =>
    let u := execute iotaStep s
    have M : u.mem=(s.write (word b p) (word b v)).mem := by
      change (s.write (s.reg 198) (s.reg 200)).mem=_
      rw [A.ptr,A.value]
    have G : IotaArgs u (p+1) n (v+1) := by
      refine ⟨?_,?_,?_,A.one⟩
      · change Bin.eval .add (s.reg 198) (s.reg 201)=_
        rw [A.ptr,A.one,wAdd]
      · change Bin.eval .sub (s.reg 199) (s.reg 201)=_
        rw [A.left,A.one,wSub h₀ (by omega)]
        rfl
      · change Bin.eval .add (s.reg 200) (s.reg 201)=_
        rw [A.value,A.one,wAdd]
    obtain ⟨t,he,I,fr⟩ := ih G (by omega) (by omega)
    have en : Exec (.loop 199 (block iotaStep)) s (1+6*(n+1)) t := by
      rw [show 1+6*(n+1)=1+iotaStep.length+1+(1+6*n) by simp [iotaStep];omega]
      exact .more (A.left ▸ wNonzero h₀ n.succ_pos) (block_exec _ _) he
    have hn : (word b p).val=p := word_exact (by omega)
    refine ⟨t,en,?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [fr _ (Or.inl (by rw [hn];omega)),M,State.write_eq]
      | succ j =>
        have hp : p+(j+1)=p+1+j := by omega
        have hv : v+(j+1)=v+1+j := by omega
        change t.mem (word b (p+(j+1)))=word b (v+(j+1))
        rw [hp,hv,I _ (by omega)]
    · intro a ha
      rw [fr _ (by omega),M]
      apply State.write_ne
      intro hg
      rw [hg,hn] at ha
      omega

theorem iota_exec (A : s.reg 198=word b p) (K : s.reg 199=word b n)
    (h₀ : n<2^b) (h₁ : p+n≤2^b) :
    ∃ t, Exec iota s (3+6*n) t ∧ Index t p n id ∧ Gather.Outside s t p n := by
  obtain ⟨t,he,H,fr⟩ :=
    sketch (s:=execute iotaStart s) (v:=0) ⟨A,K,rfl,rfl⟩ h₀ h₁
  refine ⟨t,?_,by intro j hj; simpa using H j hj,fr⟩
  rw [show 3+6*n=iotaStart.length+(1+6*n) by simp [iotaStart];omega]
  exact .seq (block_exec _ _) he

end WMI.PivotCache.IndexCopy


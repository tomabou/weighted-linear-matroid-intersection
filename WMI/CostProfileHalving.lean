import WMI.CostProfileCallbacks

/-! Runtime halving stride for a machine word with unknown width. Unit
shift by an out-of-range amount yields zero in the native ISA. Doubling
is performed until the trial shift fails. -/
namespace WMI.Cost.ProfileDriver.Halving
open WMI.RAM WMI.Packed.Walk WMI.Packed.Rows
variable {b x k : ℕ} {s : State b}

def trial : List Op := [.alu .add 218 237 237,.alu .shl 219 226 218]
def body : Cmd :=
  .seq (block trial) (.branch 219 (.op (.mov 237 218)) (.op (.lit 217 0)))
def start : List Op := [.lit 217 1,.lit 237 1]
def code : Cmd := .seq (block start) (.loop 217 body)

theorem word_twice (hb : 1<b) : 2*b≤2^b := by
  obtain ⟨n,rfl⟩ : ∃ n, b=n+2 := ⟨b-2,by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,Nat.pow_succ]
    omega

structure Ready (s : State b) (x : ℕ) : Prop where
  stride : s.reg 237 = word b x
  one : s.reg 226 = word b 1
  flag : s.reg 217 = word b 1

theorem trial_reg (A : Ready s x) (hb : 1<b) (hx : x<b) :
    (execute trial s).reg 219 = word b (if 2*x<b then 2^(2*x) else 0) := by
  have hfit : 2*x<2^b := by have := word_twice hb;omega
  change Bin.eval .shl (s.reg 226) (Bin.eval .add (s.reg 237) (s.reg 237)) = _
  rw [A.one,A.stride,wAdd,←Nat.two_mul,Bin.eval,word_exact hfit,word_exact (Nat.one_lt_two_pow (by omega))]
  split <;> simp [Nat.one_shiftLeft]

theorem loop_exec (A : Ready s (2^k)) (hb : 1<b) (hx : 2^k<b) :
    ∃ t j l, Exec (.loop 217 body) s j t ∧ j≤7*(l-k)+7 ∧ k≤l ∧
      2^l<b ∧ b≤2^l*2 ∧ t.reg 237=word b (2^l) ∧ t.mem=s.mem := by
  obtain ⟨n,hn⟩ : ∃ n, n=b-2^k := ⟨_,rfl⟩
  induction n using Nat.strong_induction_on generalizing s k with
  | h n ih =>
    have hnz := A.flag ▸ wNonzero (Nat.one_lt_two_pow (by omega)) (by decide)
    let u := execute trial s
    have Hz := trial_reg A hb hx
    have trialPos : u.reg 218 = word b (2^(k+1)) := by
      change Bin.eval .add (s.reg 237) (s.reg 237) = _
      rw [A.stride,wAdd,Nat.pow_succ,Nat.mul_two]
    by_cases hc : 2^(k+1)<b
    · have hc' : 2*2^k<b := by rw [Nat.pow_succ,Nat.mul_comm] at hc;exact hc
      rw [ite_eq_left hc'] at Hz
      have H : u.reg 219 ≠ word b 0 :=
        Hz ▸ wNonzero (Nat.pow_lt_pow_right (by decide) hc') (Nat.pow_pos (by decide))
      let v := (Op.mov 237 218).exec u
      have Hv : Ready v (2^(k+1)) := ⟨trialPos,A.one,A.flag⟩
      have hl : b-2^(k+1)<n := by
        have hp : 0<2^k := Nat.pow_pos (by decide)
        rw [Nat.pow_succ] at *
        omega
      obtain ⟨t,j,l,he,hj,hK,hlb,hmax,hout,hframe⟩ := ih _ hl Hv hc rfl
      have ht : Exec body s 5 v := .seq (block_exec trial s) (.yes H .op)
      exact ⟨t,_,l,.more hnz ht he,by have := hj;omega,by omega,hlb,hmax,hout,hframe⟩
    · have hc' : ¬2*2^k<b := by rwa [Nat.pow_succ,Nat.mul_comm] at hc
      rw [ite_eq_right hc'] at Hz
      let v := (Op.lit 217 0).exec u
      have ht : Exec body s 4 v := .seq (block_exec trial s) (.no Hz .op)
      exact ⟨v,7,k,.more hnz ht (.stop (by simp [v,Op.exec])),by omega,le_rfl,hx,by omega,A.stride,rfl⟩

theorem exec (hw : 1<b) (hs : s.reg 226=word b 1) :
    ∃ t j l, Exec code s j t ∧ j≤7*l+9 ∧ 2^l<b ∧ b≤2^l*2 ∧
      t.reg 237=word b (2^l) ∧ t.mem=s.mem := by
  let v := execute start s
  have A : Ready v (2^0) := ⟨rfl,hs,rfl⟩
  obtain ⟨t,j,l,hj,hc,hl,hb,hc',ht,hm⟩ := loop_exec A hw (by simpa using hw)
  exact ⟨t,_,l,.seq (block_exec start s) hj,by simp [start];omega,hb,hc',ht,hm⟩

theorem saves_reg (z : Reg) (h : z.val<217 ∨ 219<z.val∧z.val≠237) :
    saves z code = true := by
  have ne (j : Reg) (hj : 217≤j.val ∧ j.val≤219 ∨ j.val=237) : z≠j :=
    fun e => by rw [e] at h;omega
  simp [code,start,body,trial,block,saves,silent,
    ne 217 (by decide),ne 218 (by decide),ne 219 (by decide),ne 237 (by decide)]

end WMI.Cost.ProfileDriver.Halving


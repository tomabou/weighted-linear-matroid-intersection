import WMI.Contract
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Uniform native word width for a lease that itself uses the size
parameter C+b. Choose all constants first; no input-dependent program
or circular width assumption remains. -/
namespace WMI.Search.Build

private theorem square_le_exp (m : ℕ) (big : 4≤m) : m*m≤2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases edge : m=3
    · subst m;decide
    · have large : 4≤m := by omega
      have A : (m+1)*(m+1)≤2*(m*m) := by nlinarith
      have B := Nat.mul_le_mul_left 2 (ih large)
      rw [Nat.pow_succ]
      exact A.trans (B.trans_eq (Nat.mul_comm _ _))

private theorem log_le_base (n : ℕ) : (n+2).log2+1≤n+2 := by
  have := (Nat.log2_lt (show n+2≠0 by omega)).mpr (Nat.lt_two_pow_self (n:=n+2))
  omega

theorem self_width (cw degree : ℕ) :
    ∃ Cword e, 0<Cword ∧ 0<e ∧
      ∀ n C, C≤(n+2)^degree →
        let b := WMI.Contract.wordBits Cword n
        WMI.Contract.wordBits cw (C+b)≤b ∧ C+b+2≤(n+2)^e := by
  let m := 2*(cw+degree+4)
  let e := m+degree+3
  let c := (2:ℕ)^m
  have ep : 0<e := by unfold e;omega
  have M : cw*e≤c := by
    have L : 2*cw≤m := by unfold m;omega
    have R : e≤2*m := by unfold e m;omega
    have LE := Nat.mul_le_mul L (show m≤m by rfl)
    have eq : cw*(2*m)=(2*cw)*m := by ring
    unfold c
    exact (Nat.mul_le_mul_left cw R).trans (eq.le.trans (LE.trans (square_le_exp m (by unfold m;omega))))
  refine ⟨c,e,Nat.two_pow_pos _,ep,?_⟩
  intro n C bound b
  let k := m+degree+1
  let U := n+2
  let V := U^k
  have ub : 2≤U := by unfold U;omega
  have hC : C≤V := bound.trans (Nat.pow_le_pow_right (by omega) (by unfold k;omega))
  have hB : b≤V := by
    have A : 2^m≤U^m := Nat.pow_le_pow_left ub _
    have F := Nat.mul_le_mul A (log_le_base n)
    change (2:ℕ)^m*((n+2).log2+1)≤V
    refine F.trans ?_
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by unfold U;omega) (by unfold k;omega)
  have h2 : 2≤V := by
    have A : U^1≤U^k := Nat.pow_le_pow_right (show 0<U by omega) (show 1≤k by unfold k;omega)
    rw [pow_one] at A
    exact ub.trans A
  have size : C+b+2≤U^e := by
    have c1 : C+b+2≤3*V := by omega
    have sq : 3≤U^2 := by rw [pow_two];nlinarith
    have c2 := Nat.mul_le_mul_right V sq
    rw [show e=k+2 by unfold e k;omega,Nat.pow_add]
    exact c1.trans ((Nat.mul_comm 3 V).le.trans (by simpa only [Nat.mul_comm] using c2))
  have lg : (C+b+2).log2+1≤e*((n+2).log2+1) := by
    have A : U^e< (2^((n+2).log2+1))^e :=
      Nat.pow_lt_pow_left Nat.lt_log2_self ep.ne'
    have T : C+b+2<2^(e*((n+2).log2+1)) := by
      rw [Nat.mul_comm e, Nat.pow_mul]
      exact size.trans_lt A
    have S := (Nat.log2_lt (show C+b+2≠0 by omega)).mpr T
    omega
  have B := Nat.mul_le_mul_left cw lg
  have product := Nat.mul_le_mul_right ((n+2).log2+1) M
  have E : cw*(e*((n+2).log2+1))=(cw*e)*((n+2).log2+1) := (Nat.mul_assoc _ _ _).symm
  exact ⟨B.trans (E.le.trans product),size⟩

theorem local_power_fit {m g b : ℕ} (deg : 0<g) (width : WMI.Contract.wordBits g m≤b) :
    (m+2)^g<2^b := by
  have H : (m+2)^g<(2^((m+2).log2+1))^g :=
    Nat.pow_lt_pow_left Nat.lt_log2_self deg.ne'
  rw [←Nat.pow_mul,Nat.mul_comm] at H
  exact H.trans_le (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) width)

end WMI.Search.Build

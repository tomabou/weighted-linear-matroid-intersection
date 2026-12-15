import WMI.SearchPriceSelfWidth

/-! Monotone threshold version: the final code's actual width may be
larger than the minimum selected for a lease. -/
namespace WMI.Search.Build

def minimumFactor (cw degree : ℕ) := 2^(2*(cw+degree+4))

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

theorem self_width_atLeast (cw degree c : ℕ) (h : minimumFactor cw degree≤c) :
    ∀ n C, C≤(n+2)^degree →
      let b := WMI.Contract.wordBits c n
      WMI.Contract.wordBits cw (C+b)≤b ∧ C+b+2≤(n+2)^(c.log2+degree+4) := by
  let m := c.log2
  have tc : 0<c := (Nat.two_pow_pos _).trans_le h
  have hm : 2*(cw+degree+4)≤m := (Nat.le_log2 tc.ne').mpr h
  let e := m+degree+4
  have ep : 0<e := by unfold e;omega
  have M : cw*e≤c := by
    have L : 2*cw≤m := by omega
    have R : e≤2*m := by unfold e;omega
    have LE := Nat.mul_le_mul L (show m≤m by rfl)
    have eq : cw*(2*m)=(2*cw)*m := by ring
    have upto : 2^m≤c := Nat.log2_self_le tc.ne'
    exact (Nat.mul_le_mul_left cw R).trans (eq.le.trans (LE.trans ((square_le_exp m (by omega)).trans upto)))
  intro n C bound b
  let k := m+degree+2
  let U := n+2
  let V := U^k
  have ub : 2≤U := by unfold U;omega
  have hC : C≤V := bound.trans (Nat.pow_le_pow_right (by omega) (by unfold k;omega))
  have hB : b≤V := by
    have A : 2^(m+1)≤U^(m+1) := Nat.pow_le_pow_left ub _
    have F := Nat.mul_le_mul (Nat.lt_log2_self (n:=c)).le (log_le_base n)
    change c*((n+2).log2+1)≤V
    refine F.trans ((Nat.mul_le_mul_right _ A).trans ?_)
    change U^(m+1)*U≤U^k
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

end WMI.Search.Build


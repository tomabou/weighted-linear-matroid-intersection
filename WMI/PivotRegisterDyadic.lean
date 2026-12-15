import WMI.PivotRegisterRates
import WMI.CostFull

/-!
# Actual lane geometry versus the aspect dispatch

The logarithmic middle branch uses the largest power of two within the
input-size lane allowance. The bounded-aspect branch uses singleton
packets. No word-size assumption depending on `n` is imposed outside
the dispatch predicate.
-/

namespace WMI.PivotCache.Rebase.Register
open WMI.Cost WMI.Contract WMI.RAM
variable {n r Q H b : ℕ} {η ρ : ℝ}

def depth (r n Q : ℕ) :=
  if n ≤ r^(3*(Q+4)) then 0 else (logUnit n).log2

structure Dyadic (r n H : ℕ) (ρ : ℝ) : Prop where
  pos : 0<r
  width : r≤n
  lanes : 2^H≤r
  short : r*2^H≤n
  fits : 2^H≤logUnit n
  nonneg : 0≤ρ
  ratio : 1/(2:ℝ)^H≤2*ρ
  dense : r*r≤n+r ∨ 1≤ρ

namespace Dyadic

private theorem midrank (hr : 0<r) (_hn : r≤n) (large : r^(3*(Q+4))<n)
    (mid : n.log2*n.log2<r) : 16≤r := by
  have hr' : 2≤r := by
    by_contra! no
    have er : r=1 := by omega
    rw [er,one_pow] at large
    have hlg : 1≤n.log2 := by
      by_contra! bad
      have := (Nat.log2_lt (by omega : n≠0)).mp bad
      omega
    have h := Nat.mul_le_mul hlg hlg
    omega
  have bound := (Nat.pow_le_pow_left hr' (3*(Q+4))).trans_lt large
  have de : 4≤n.log2 := by
    by_contra! bad
    have he := (Nat.log2_lt (by omega : n≠0)).mp bad
    exact (lt_irrefl n) (lt_trans he (lt_of_le_of_lt (Nat.pow_le_pow_right
      (by decide : 0<2) (by omega : 4≤3*(Q+4))) bound))
  exact (Nat.mul_le_mul de de).trans mid.le

private theorem lane_mid (hr : 16≤r) (hn : r≤n) (mid : n.log2*n.log2<r) :
    logUnit n≤r := by
  have H : 4 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast hr)
  have g : L n ≤ r := by
    refine (L_middle (by omega) mid).trans ?_
    exact (mul_le_mul_of_nonneg_right H (by positivity)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg r))
  unfold L at g
  exact_mod_cast g

theorem canonical (hr : 0<r) (hn : r≤n) (mode : Full.Mode n r Q) (hη : 0≤η) :
    Dyadic r n (depth r n Q) ((r:ℝ)^η/Full.lanes n r Q) := by
  have hp : 1≤(r:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hr) hη
  unfold depth Full.lanes
  split
  next small =>
    simp only [div_one]
    exact ⟨hr,hn,by simpa,by simpa,by simp [logUnit],by linarith,
      by simp; linarith,.inr hp⟩
  next large =>
    have mid := mode.resolve_left large
    have g := midrank hr hn (lt_of_not_ge large) mid
    have low : 2^(logUnit n).log2 ≤ logUnit n :=
      Nat.log2_self_le (by unfold logUnit;omega)
    have cap := low.trans (lane_mid g hn mid)
    have sq : r*r≤n := by
      rw [←pow_two]
      exact (Nat.pow_le_pow_right hr (by omega : 2≤3*(Q+4))).trans (lt_of_not_ge large).le
    have Lp := L_pos n
    have ratio : L n ≤ 2*(2:ℝ)^(logUnit n).log2 := by
      have upper : logUnit n < 2^((logUnit n).log2+1) := Nat.lt_log2_self
      rw [pow_succ,Nat.mul_comm] at upper
      unfold L
      exact_mod_cast upper.le
    refine ⟨hr,hn,cap,(Nat.mul_le_mul_left _ cap).trans sq,low,by positivity,?_,
      .inl (sq.trans (Nat.le_add_right _ _))⟩
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) Lp,one_mul]
    exact ratio.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) hp) (by positivity))

theorem words (hr : 0<r) (hn : r≤n) (mode : Full.Mode n r Q) (c : ℕ) :
    wordBits c n ≤ (c*((3*(Q+4)+1)*4))*r := by
  have base : logUnit n≤(3*(Q+4)+1)*4*r := by
    rcases mode with small|mid
    · have h := L_polynomial hr small
      have hl : logUnit n≤(3*(Q+4)+1)*logUnit r := by
        unfold L at h
        exact_mod_cast h
      have len : logUnit r≤4*r := by
        unfold logUnit
        have main := Nat.log2_le_self (r+2)
        omega
      rw [Nat.mul_assoc]
      exact hl.trans (Nat.mul_le_mul_left _ len)
    · have hs : 1≤Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
      have top : Real.sqrt r ≤ r := (le_mul_of_one_le_right (by positivity) hs).trans_eq
        (Real.mul_self_sqrt (Nat.cast_nonneg r))
      have h := (L_middle (hr.trans_le hn) mid).trans
        (mul_le_mul_of_nonneg_left top (by norm_num : (0:ℝ)≤4))
      have hl : logUnit n≤4*r := by unfold L at h;exact_mod_cast h
      exact hl.trans (Nat.mul_le_mul_right r (by omega))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ base

theorem level (D : Dyadic r n H ρ) : H+1≤logUnit r := by
  unfold logUnit
  apply Nat.succ_le_succ
  by_contra! bad
  exact (Nat.not_lt_of_ge (D.lanes.trans (Nat.le_add_right _ _)))
    ((Nat.log2_lt (by omega : r+2 ≠ 0)).mp bad)

end Dyadic
end WMI.PivotCache.Rebase.Register

import WMI.SearchCrossWalk
import WMI.GXRackCount
import WMI.PivotRegisterDyadic
import WMI.SearchCutoffPad

/-! Actual filter width and the two allowed dyadic aspects.  The
finite-word bit search is bounded using its true stride; it is not
charged as if the word necessarily had only the active lane count. -/
namespace WMI.Search.Cross
open WMI.RAM WMI.GX.Net.Physical
variable {b d r n : ℕ} {s : State b}

def filterShift (b : ℕ) := (b-1).log2

theorem filterScale (hb : 1<b) : Scale b (filterShift b) := by
  have hz : b-1≠0 := by omega
  have lo := Nat.log2_self_le hz
  have hi := Nat.lt_log2_self (n:=b-1)
  change b-1<2^(filterShift b+1) at hi
  rw [Nat.pow_succ] at hi
  exact ⟨hb,by unfold filterShift;omega,by omega⟩

theorem shift_eq (S : Scale b d) : d=filterShift b := by
  symm
  unfold filterShift
  refine (Nat.log2_eq_iff (by have := S.width;omega : b-1≠0)).2 ⟨?_,?_⟩
  · have := S.fit
    omega
  · rw [Nat.pow_succ]
    have := S.span
    have := S.width
    omega

theorem rack_filter_stride (I : RackCount.Header s r n) :
    Scale b (filterShift b) ∧ (s.reg 1).val=2^filterShift b :=
  ⟨filterScale I.big,I.stride⟩

theorem shift_succ_le_bits (S : Scale b d) : d+1≤b := by
  have t := Nat.lt_two_pow_self (n:=d)
  have h := S.fit
  omega

end WMI.Search.Cross

namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.Search.Cross WMI.PivotCache.Rebase.Register
noncomputable section
variable {r n b H cw Q shift τ hgt : ℕ} {η : ℝ}

def wordRank (cw Q : ℕ) := 4*cw*(3*(Q+4)+1)
def wordRatio (cw Q : ℕ) := cw*(3*(Q+4)+1)+2*cw

theorem log_mono (h : r≤n) : L r≤L n := by
  have x : r+2<2^((n+2).log2+1) :=
    (show r+2≤n+2 by omega).trans_lt Nat.lt_log2_self
  have y := (Nat.log2_lt (by omega : r+2≠0)).mpr x
  unfold L logUnit
  exact_mod_cast (show (r+2).log2+1≤(n+2).log2+1 by omega)

theorem height_rank (h : hgt=Cuts.height r) :
    (hgt:ℝ)+1≤3*L r := by
  have lo : r<2^logUnit r := by unfold logUnit;exact (show r<r+2 by omega).trans Nat.lt_log2_self
  have hi : 2*r<2^(logUnit r+1) := by
    rw [Nat.pow_succ,Nat.mul_comm 2 r]
    exact Nat.mul_lt_mul_of_pos_right lo (by decide)
  have ge : 1≤logUnit r := by unfold logUnit;omega
  by_cases hr : r=0
  · subst r; subst hgt
    unfold Cuts.height L logUnit
    norm_num
  · have z := (Nat.log2_lt (show r*2≠0 by omega)).mpr (by simpa only [Nat.mul_comm] using hi)
    have w : hgt+1≤3*logUnit r := by
      rw [h,Cuts.height]
      omega
    unfold L
    exact_mod_cast w

theorem dyadic_fits (hh : H=depth r n Q) (hr : 0<r) (hn : r≤n) (mode : Full.Mode n r Q) :
    (H:ℝ)+1≤L r ∧ (2:ℝ)^H≤4*Real.sqrt r ∧
      Full.lanes n r Q≤2*(2:ℝ)^H := by
  subst H
  have D := Dyadic.canonical hr hn mode (by norm_num : (0:ℝ)≤0)
  have ld : (depth r n Q:ℝ)+1≤L r := by unfold L;exact_mod_cast D.level
  refine ⟨ld,?_,?_⟩
  · unfold depth
    split
    next =>
      have H := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_of_lt hr : (1:ℝ)≤r)
      simp only [pow_zero]
      linarith
    next h =>
      have q : (2:ℝ)^(logUnit n).log2≤L n := by
        unfold L
        exact_mod_cast Nat.log2_self_le (show logUnit n≠0 by unfold logUnit;omega)
      exact q.trans (L_middle (hr.trans_le hn) (mode.resolve_left h))
  · unfold Full.lanes depth
    split
    next => norm_num
    next =>
      have B : logUnit n≤2*2^(logUnit n).log2 := by
        have h := Nat.lt_log2_self (n:=logUnit n)
        rw [Nat.pow_succ] at h
        omega
      unfold L
      exact_mod_cast B

theorem scalar_or_packed (clock : H=depth r n Q) (hr : 0<r) :
    2^H=1 ∨ r*r≤n := by
  subst H
  unfold depth
  split
  next =>
    exact Or.inl rfl
  next q =>
    have w := Nat.pow_le_pow_right hr (show 2≤3*(Q+4) by omega)
    rw [pow_two] at w
    exact Or.inr (w.trans (Nat.le_of_lt (Nat.lt_of_not_ge q)))

theorem ordinary_bits (hr : 0<r) (hn : r≤n) (mode : Full.Mode n r Q)
    (B : b≤wordBits cw n) :
    b≤wordRank cw Q*r :=
  B.trans (by
    have U := Dyadic.words hr hn mode cw
    convert U using 1
    unfold wordRank
    ring)

theorem shift_rank (S : WMI.Search.Cross.Scale b shift) (B : b≤D*r) :
    (shift:ℝ)+1≤((D:ℝ)+1)*L r := by
  have powD : D≤(r+2)^D :=
    (Nat.lt_two_pow_self (n:=D)).le.trans (Nat.pow_le_pow_left (by omega) _)
  have lo : r+2<2^logUnit r := by unfold logUnit;exact Nat.lt_log2_self
  have hi : b<2^((D+1)*logUnit r) := by
    refine (B.trans (show D*r≤(r+2)^(D+1) from ?_)).trans_lt ?_
    · rw [Nat.pow_succ]
      exact Nat.mul_le_mul powD (by omega)
    · rw [Nat.mul_comm (D+1),Nat.pow_mul]
      exact Nat.pow_lt_pow_left lo (by omega)
  have Q : shift<(D+1)*logUnit r := by
    by_contra! nh
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) nh)) (S.fit.trans hi)
  unfold L
  exact_mod_cast Nat.succ_le_of_lt Q

theorem ordinary_ratio (hh : H=depth r n Q) (hr : 0<r) (hn : r≤n) (m : Full.Mode n r Q)
    (B : b≤wordBits cw n) : (b:ℝ)/(2:ℝ)^H≤(wordRatio cw Q:ℝ)*L r := by
  have F : (b:ℝ)≤(cw:ℝ)*L n := by unfold L;exact_mod_cast B
  have p := (dyadic_fits hh hr hn m).2.2
  by_cases isSmall : n≤r^(3*(Q+4))
  · have ell := L_polynomial hr isSmall
    have clock : H=0 := by simpa only [depth,ite_eq_left isSmall] using hh
    rw [clock,pow_zero,div_one]
    have E := mul_le_mul_of_nonneg_left ell (show (0:ℝ)≤cw by positivity)
    unfold wordRatio
    push_cast at E ⊢
    have L0 := L_pos r
    linarith only [F,E,show 0≤2*(cw:ℝ)*L r by positivity]
  · rw [Full.lanes,ite_eq_right isSmall] at p
    have U := F.trans (mul_le_mul_of_nonneg_left p (show (0:ℝ)≤cw by positivity))
    have W : (b:ℝ)/(2:ℝ)^H≤2*cw := by apply (div_le_iff₀ (by positivity)).2;linarith only [U]
    refine W.trans ?_
    have w : (2:ℝ)*cw≤(wordRatio cw Q:ℝ) := by
      unfold wordRatio
      push_cast
      exact le_add_of_nonneg_left (by positivity)
    exact w.trans (le_mul_of_one_le_right (by positivity) (L_ge r))

end
end WMI.Search.Build.TrialRate

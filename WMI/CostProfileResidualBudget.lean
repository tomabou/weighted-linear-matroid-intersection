import WMI.CostProfileWideBudget

/-! A node fee proportional to the number of packed packets times
z^(1+η), plus a fixed polynomial in its height z, accumulates to the
usual wide branch budget. This theorem only prices the provided
native per-node contract; it does not implement the residual itself. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.Cost.Aspect
variable {r n h : ℕ}

theorem packets_fraction (hr : 0<r) (hn : r≤n) :
    (Rows.parts n (Nat.sqrt r):ℝ) ≤ 4*(n:ℝ)/Real.sqrt (r:ℝ) := by
  let L := Nat.sqrt r
  let p := Rows.parts n L
  have hL : 0<L := Nat.sqrt_pos.mpr hr
  have hLn : L≤n := (Nat.sqrt_le_self r).trans hn
  have hpl : p*L ≤ n+L-1 := Nat.div_mul_le_self _ _
  have hpr : p*L≤2*n := by omega
  have hsq : r < (L+1)*(L+1) := Nat.lt_succ_sqrt _
  have hB : (L+1)*(L+1)≤(2*L)*(2*L) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hs : (r:ℝ)≤(2*(L:ℝ))^2 := by
    rw [pow_two]
    exact_mod_cast hsq.le.trans hB
  have hp : Real.sqrt (r:ℝ) ≤ 2*(L:ℝ) := by
    have hS := Real.sq_sqrt (show 0≤(r:ℝ) by positivity)
    nlinarith only [hs,hS,Real.sqrt_nonneg (r:ℝ),Nat.cast_nonneg (α:=ℝ) L]
  change (p:ℝ) ≤ _
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hr))).2
  have hh := mul_le_mul_of_nonneg_left hp (show 0≤(p:ℝ) by positivity)
  have he : (p:ℝ)*(L:ℝ)≤2*(n:ℝ) := by exact_mod_cast hpr
  linarith

noncomputable def feeConstant (A B η ν : ℝ) :=
  (4*A)*((2:ℝ)^(1+η))/((2:ℝ)^(1+η)-2) + B*((2:ℝ)^ν)/((2:ℝ)^ν-2)

theorem residual_to_wide (fee : ℕ → ℕ) (A B η ν : ℝ) (p qB : ℕ)
    (hA : 0≤A) (hB : 0≤B) (hη : 0<η) (hν : 1<ν) (exp : 2*ν≤(qB:ℝ)+4)
    (hr : 0<r) (hn : r≤n) (mode : WMI.Cost.WideFull.Mode n r qB)
    (hH : 2^h<2*(r*r))
    (feeFit : ∀ j, (fee j:ℝ) ≤
      A*(Rows.parts n (Nat.sqrt r):ℝ)*(2:ℝ)^((1+η)*(j:ℝ))+B*(2:ℝ)^(ν*(j:ℝ))) :
    (residualTree fee h:ℝ) ≤ feeConstant A B η ν * branch n r (p+1) (qB+4) η := by
  let U : ℝ := 1+η
  let P : ℝ := (n:ℝ)/Real.sqrt r
  let D : ℝ := 4*A*P
  let W : ℝ := branch n r (p+1) (qB+4) η
  have hroot : (0:ℝ)<r := by exact_mod_cast hr
  have hU : 1<U := by dsimp [U];linarith
  have hP : 0≤P := by unfold P;positivity
  have hD : 0≤D := by unfold D;positivity
  have pU : 0<(2:ℝ)^U-2 := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hU
    rw [Real.rpow_one] at hh
    linarith
  have pV : 0<(2:ℝ)^ν-2 := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hν
    rw [Real.rpow_one] at hh
    linarith
  have mainFee (j : ℕ) : (fee j:ℝ)≤D*(2:ℝ)^(U*(j:ℝ))+B*(2:ℝ)^(ν*(j:ℝ)) := by
    have pack : A*(Rows.parts n (Nat.sqrt r):ℝ)≤D := calc
      _ ≤ A*(4*(n:ℝ)/Real.sqrt (r:ℝ)) := mul_le_mul_of_nonneg_left (packets_fraction hr hn) hA
      _ = D := by unfold D P; ring
    exact (feeFit j).trans (add_le_add
      (mul_le_mul_of_nonneg_right pack (show 0≤(2:ℝ)^(U*(j:ℝ)) from Real.rpow_nonneg (by norm_num) _)) le_rfl)
  have hwhole := residual_geometric fee hD hB hU hν mainFee h
  have hmax : (2:ℝ)^h≤2*(r:ℝ)^2 := by exact_mod_cast (by simpa [pow_two] using hH.le)
  have hpow (s : ℝ) (hs : 0≤s) : (2:ℝ)^(s*(h:ℝ))≤(2:ℝ)^s*(r:ℝ)^(2*s) := by
    rw [mul_comm s,Real.rpow_natCast_mul (by norm_num)]
    refine (Real.rpow_le_rpow (by positivity) hmax hs).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have eq : ((r:ℝ)^2)^s=(r:ℝ)^(2*s) := by
      rw [←Real.rpow_natCast (r:ℝ) 2,←Real.rpow_mul hroot.le]
      norm_num
    rw [eq]
  let a₀ : ℝ := 4*A*((2:ℝ)^U)/((2:ℝ)^U-2)
  let b₀ : ℝ := B*((2:ℝ)^ν)/((2:ℝ)^ν-2)
  have aPos : 0≤a₀ := by unfold a₀; positivity
  have bPos : 0≤b₀ := by unfold b₀; positivity
  have Wterm : W = (n:ℝ)*((r:ℝ)^(2+2*η)/Real.sqrt r)+aux n r (p+1) (qB+4) := by
    unfold W branch
    rw [ite_eq_right (not_le_of_gt mode.1),ite_eq_right (not_lt_of_ge mode.2)]
  have uA : P*(r:ℝ)^(2*U)≤W := by
    have expU : 2*U=2+2*η := by unfold U;ring
    rw [expU,Wterm]
    have eq : P*(r:ℝ)^(2+2*η)=(n:ℝ)*((r:ℝ)^(2+2*η)/Real.sqrt r) := by unfold P;ring
    rw [eq]
    exact le_add_of_nonneg_right ((show (0:ℝ)≤L n*(r:ℝ)^4 by have := L_pos n;positivity).trans
      (Summary.Record.reduced_extra (q:=qB) p hr hn))
  have uB : (r:ℝ)^(2*ν)≤W := by
    have hr₁ : 1≤(r:ℝ) := by exact_mod_cast hr
    have hn₁ : 1≤(n:ℝ) := by exact_mod_cast (hr.trans_le hn)
    have E : 2*ν≤((qB+4:ℕ):ℝ) := by push_cast;exact exp
    have H := Real.rpow_le_rpow_of_exponent_le hr₁ E
    rw [Real.rpow_natCast] at H
    have Haux : (r:ℝ)^(qB+4)≤aux n r (p+1) (qB+4) := by
      unfold aux
      have hn2 := Real.one_le_rpow hn₁ (show (0:ℝ)≤(1:ℝ)/3 by norm_num)
      have hl := one_le_pow₀ (L_ge n) (n:=p+1)
      exact (le_mul_of_one_le_left (by positivity : (0:ℝ)≤(r:ℝ)^(qB+4)) hn2).trans
        (le_mul_of_one_le_right (by positivity) hl)
    rw [Wterm]
    exact H.trans (Haux.trans (le_add_of_nonneg_left (by positivity)))
  have ea : (D/((2:ℝ)^U-2))*((2:ℝ)^U*(r:ℝ)^(2*U))=a₀*(P*(r:ℝ)^(2*U)) := by
    unfold a₀ D
    ring
  have eb : (B/((2:ℝ)^ν-2))*((2:ℝ)^ν*(r:ℝ)^(2*ν))=b₀*(r:ℝ)^(2*ν) := by
    unfold b₀
    ring
  calc
    _ ≤ (D/((2:ℝ)^U-2))*(2:ℝ)^(U*(h:ℝ)) + (B/((2:ℝ)^ν-2))*(2:ℝ)^(ν*(h:ℝ)) := hwhole
    _ ≤ (D/((2:ℝ)^U-2))*((2:ℝ)^U*(r:ℝ)^(2*U)) +
        (B/((2:ℝ)^ν-2))*((2:ℝ)^ν*(r:ℝ)^(2*ν)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hpow U (by linarith)) (by positivity))
        (mul_le_mul_of_nonneg_left (hpow ν (by linarith)) (by positivity))
    _ = a₀*(P*(r:ℝ)^(2*U))+b₀*(r:ℝ)^(2*ν) := by rw [ea,eb]
    _ ≤ a₀*W+b₀*W := add_le_add (mul_le_mul_of_nonneg_left uA aPos) (mul_le_mul_of_nonneg_left uB bPos)
    _ = _ := by unfold feeConstant; rw [add_mul]

end WMI.Cost.ProfileDriver


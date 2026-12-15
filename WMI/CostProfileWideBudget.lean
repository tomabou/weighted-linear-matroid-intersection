import WMI.CostProfileBudget

/-! Absorb every already implemented native selector instruction into
the all-aspect tariff. Any remaining residual fee is explicit. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.Cost.Aspect
variable {F : Type} [Field F] {b q r n d : ℕ} {a : Problem F r n}

def nonResidualConstant (e : F ≃ Fin q) (c : ℕ) :=
  1700+100*q+12*(35+Tape.cost (Image.codec e))+40*c

theorem selector_branch (e : F ≃ Fin q) (residual : Cmd) (fee : ℕ → ℕ) (M c p qB : ℕ)
    (ha : a.admissible d) (R : SelectorRoom b q r n) (native : Supply e b r n residual fee)
    (hw : b≤c*logUnit n) (mode : WideFull.Mode n r qB) {η : ℝ} (hη : 0≤η)
    (res : ∀ h, r*r≤2^h → 2^h<2*(r*r) →
      (residualTree fee h:ℝ)≤(M:ℝ)*branch n r (p+1) (qB+4) η) :
    ProfileOrder.Selector e a d b (selectorCmd e residual)
      (((M+nonResidualConstant e c:ℕ):ℝ)*branch n r (p+1) (qB+4) η) := by
  apply selector e residual fee _ ha R native
  intro h l hR hZ hBit hCover
  have X := independently_paid e fee ha.1 ha.2.1 hR hZ hBit hw
  let B := branch n r (p+1) (qB+4) η
  have hBB : B = main n r (2*η)+aux n r (p+1) (qB+4) := by
    unfold B branch
    rw [ite_eq_right (not_le_of_gt mode.1),ite_eq_right (not_lt_of_ge mode.2),wide_div r ha.1]
    rfl
  have hAux := Summary.Record.reduced_extra (q:=qB) p ha.1 ha.2.1
  have hB₂ : (logUnit n:ℝ)*(r:ℝ)^4≤B := by
    unfold L at hAux
    rw [hBB]
    exact hAux.trans (le_add_of_nonneg_left (by unfold main;positivity))
  have nat_sqrt : ((Nat.sqrt r:ℕ):ℝ)≤Real.sqrt (r:ℝ) := by
    have sq := Nat.sqrt_le' r
    have hh : ((Nat.sqrt r:ℕ):ℝ)^2≤r := by exact_mod_cast sq
    have hsq := Real.sq_sqrt (show 0≤(r:ℝ) by positivity)
    nlinarith only [hh,hsq,Real.sqrt_nonneg (r:ℝ),Nat.cast_nonneg (α:=ℝ) (Nat.sqrt r)]
  have hbase : (n:ℝ)*(r:ℝ)*Real.sqrt (r:ℝ)=main n r 0 := by
    unfold main
    rw [Real.sqrt_eq_rpow,show (3:ℝ)/2+0=1+1/2 by norm_num,
      Real.rpow_add (by exact_mod_cast ha.1),Real.rpow_one]
    ring
  have hB₁ : (n:ℝ)*(r:ℝ)*(Nat.sqrt r:ℝ)≤B := by
    calc
      _ ≤ (n:ℝ)*(r:ℝ)*Real.sqrt (r:ℝ) := mul_le_mul_of_nonneg_left nat_sqrt (by positivity)
      _ = main n r 0 := hbase
      _ ≤ main n r (2*η) := main_mono n ha.1 (by linarith)
      _ ≤ B := by rw [hBB]; exact le_add_of_nonneg_right ((show (0:ℝ)≤L n*(r:ℝ)^4 by have := L_pos n;positivity).trans hAux)
  have xn : (selectorBill e r n h l fee:ℝ) ≤ (residualTree fee h:ℝ) +
      ((1200+100*q+12*(35+Tape.cost (Image.codec e)):ℕ):ℝ)*((n:ℝ)*(r:ℝ)*(Nat.sqrt r:ℝ)) +
      ((500+40*c:ℕ):ℝ)*((logUnit n:ℝ)*(r:ℝ)^4) := by
    exact_mod_cast (by simpa only [Nat.mul_assoc] using X)
  have h1 := mul_le_mul_of_nonneg_left hB₁ (Nat.cast_nonneg (α:=ℝ) _ :
    0≤((1200+100*q+12*(35+Tape.cost (Image.codec e)):ℕ):ℝ))
  have h2 := mul_le_mul_of_nonneg_left hB₂ (Nat.cast_nonneg (α:=ℝ) _ :
    0≤((500+40*c:ℕ):ℝ))
  have hh := res h hR hZ
  change _ ≤ (((M+nonResidualConstant e c:ℕ):ℝ)*B)
  unfold nonResidualConstant
  push_cast at xn h1 h2 ⊢
  linarith

theorem residual_geometric (fee : ℕ → ℕ) {A B u v : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hu : 1<u) (hv : 1<v)
    (feeFit : ∀ h, (fee h:ℝ) ≤ A*(2:ℝ)^(u*(h:ℝ))+B*(2:ℝ)^(v*(h:ℝ))) (h : ℕ) :
    (residualTree fee h:ℝ) ≤ (A/((2:ℝ)^u-2))*(2:ℝ)^(u*(h:ℝ)) +
      (B/((2:ℝ)^v-2))*(2:ℝ)^(v*(h:ℝ)) := by
  have pu : 0<(2:ℝ)^u-2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hu
    rw [Real.rpow_one] at this
    linarith
  have pv : 0<(2:ℝ)^v-2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hv
    rw [Real.rpow_one] at this
    linarith
  induction h with
  | zero => simp [residualTree];positivity
  | succ h ih =>
    have ar := div_mul_cancel₀ A pu.ne'
    have br := div_mul_cancel₀ B pv.ne'
    have equationU : (2:ℝ)^(u*((h+1:ℕ):ℝ))=(2:ℝ)^(u*(h:ℝ))*(2:ℝ)^u := by
      push_cast
      rw [mul_add,mul_one,Real.rpow_add (by norm_num)]
    have equationV : (2:ℝ)^(v*((h+1:ℕ):ℝ))=(2:ℝ)^(v*(h:ℝ))*(2:ℝ)^v := by
      push_cast
      rw [mul_add,mul_one,Real.rpow_add (by norm_num)]
    have U := congrArg (fun x : ℝ => x*(2:ℝ)^(u*(h:ℝ))) ar
    have V := congrArg (fun x : ℝ => x*(2:ℝ)^(v*(h:ℝ))) br
    rw [residualTree,equationU,equationV]
    push_cast
    nlinarith only [ih,feeFit h,U,V]

end WMI.Cost.ProfileDriver


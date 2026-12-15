import WMI.CostProfileGroupBill

/-! Uniform residual fee over every node at a given depth. No input
value or hidden rank parameter appears in the deposited tariff. -/
namespace WMI.Cost.ProfileDriver.Groups
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract

noncomputable def residualNodeFee (b q P C : ℕ) (time η : ℝ) (h : ℕ) :=
  let m := 2^h
  precursorConstant q*m^3+17*b*m+
  ((groupFee q m m (m^C) (mulFee time (1+(C:ℝ)+η/2) m)+12)*Rows.parts P (m^C)+C+10)

def nodeA (q c : ℕ) (time : ℝ) := 148+25*(q:ℝ)+(tariff q:ℝ)+time+51*(c:ℝ)
def nodeB (q C : ℕ) (time : ℝ) := 148+25*(q:ℝ)+(tariff q:ℝ)+time+(precursorConstant q:ℝ)+(C:ℝ)+10
def nodeExponent (C : ℕ) (η : ℝ) := (C:ℝ)+3+η

theorem groupFee_mono {q m k cap f : ℕ} (hk : k≤m) :
    groupFee q m k cap f≤groupFee q m m cap f := by
  unfold groupFee ABI.lowerTicks WMI.PivotCache.IndexCopy.rectCost
    WMI.TensorPrune.TailRows.ticks Broadcast.ticks
  gcongr

theorem exact_node_le {b q P C h k : ℕ} {time η : ℝ} (hk : k≤2^h) :
    precursorFee b q (2^h) k+
      ((groupFee q (2^h) k ((2^h)^C) (mulFee time (1+(C:ℝ)+η/2) (2^h))+12)*
        Rows.parts P ((2^h)^C)+C+10) ≤ residualNodeFee b q P C time η h := by
  have Pre := precursor_bill (b:=b) (q:=q) (Nat.two_pow_pos h) hk
  have G := groupFee_mono (q:=q) (cap:=(2^h)^C) (f:=mulFee time (1+(C:ℝ)+η/2) (2^h)) hk
  have g' := Nat.mul_le_mul_right (Rows.parts P ((2^h)^C)) (Nat.add_le_add_right G 12)
  dsimp [residualNodeFee]
  omega

theorem tariff_node {b q P C c h : ℕ} {time η : ℝ} (hC : 0<C)
    (ht : 0≤time) (hη : 0≤η) (width : b≤3*c*P) :
    (residualNodeFee b q P C time η h:ℝ) ≤
      nodeA q c time*(P:ℝ)*(2:ℝ)^((1+η)*(h:ℝ))+
      nodeB q C time*(2:ℝ)^(nodeExponent C η*(h:ℝ)) := by
  let m : ℕ := 2^h
  let α : ℝ := 1+(C:ℝ)+η/2
  let A : ℝ := 148+25*(q:ℝ)+(tariff q:ℝ)+time
  let U : ℝ := (2:ℝ)^((1+η)*(h:ℝ))
  let V : ℝ := (2:ℝ)^((1+(C:ℝ)+η)*(h:ℝ))
  let Z : ℝ := (2:ℝ)^(nodeExponent C η*(h:ℝ))
  let charge := groupFee q m m (m^C) (mulFee time α m)
  have H := grouped_fee P C h charge A η (by unfold A;positivity) hη
    (group_fee_uniform (q:=q) (h:=h) (k:=m) hC hη ht le_rfl)
  have H' : ((((charge+12)*Rows.parts P (m^C)+C+10:ℕ)):ℝ)≤
      A*(P:ℝ)*U+A*V+(C:ℝ)+10 := H
  have hV : V≤Z := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold nodeExponent
    linarith
  have hU : (m:ℝ)≤U := by
    unfold m U
    rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hZ : (m:ℝ)^3≤Z := by
    unfold m Z
    rw [Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    unfold nodeExponent
    nlinarith [mul_nonneg hη (show 0≤(h:ℝ) from by positivity)]
  have Z1 : 1≤Z := by
    unfold Z
    apply Real.one_le_rpow (by norm_num)
    unfold nodeExponent
    positivity
  have width' : (b:ℝ)≤3*(c:ℝ)*(P:ℝ) := by exact_mod_cast width
  have s₀ := mul_le_mul_of_nonneg_right width' (show 0≤17*(m:ℝ) by positivity)
  have s₁ := mul_le_mul_of_nonneg_left hU (by positivity : 0≤51*(c:ℝ)*(P:ℝ))
  have s₂ := mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α:=ℝ) (precursorConstant q))
  have s₃ := mul_le_mul_of_nonneg_left hV (show 0≤A from by unfold A;positivity)
  have s₄ := mul_le_mul_of_nonneg_left Z1 (by positivity : 0≤(C:ℝ)+10)
  change ((precursorConstant q*m^3+17*b*m+
      ((charge+12)*Rows.parts P (m^C)+C+10):ℕ):ℝ) ≤ _
  push_cast at H' ⊢
  change _ ≤ (A+51*(c:ℝ))*(P:ℝ)*U+(A+(precursorConstant q:ℝ)+(C:ℝ)+10)*Z
  nlinarith only [H',s₀,s₁,s₂,s₃,s₄]

theorem tariff_node_log {b q r N C c h : ℕ} {time η : ℝ} (hC : 0<C)
    (ht : 0≤time) (hη : 0≤η) (hr : 0<r) (hrN : r≤N) (width : b≤c*logUnit N) :
    (residualNodeFee b q (Rows.parts N r.sqrt) C time η h:ℝ) ≤
      nodeA q c time*(Rows.parts N r.sqrt:ℝ)*(2:ℝ)^((1+η)*(h:ℝ))+
      nodeB q C time*(2:ℝ)^(nodeExponent C η*(h:ℝ)) := by
  apply tariff_node hC ht hη
  exact width.trans ((Nat.mul_le_mul_left c (log_packets hr hrN)).trans_eq (by ring))

end WMI.Cost.ProfileDriver.Groups


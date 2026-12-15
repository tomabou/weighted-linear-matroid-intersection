import WMI.SearchPriceWordGeometry
import WMI.SearchPriceOverheadWhole
import WMI.CostReducedBillPoly

/-! A fixed-parameter tariff for the actual per-cap search. The
ordinary branch pays rank logarithms after the dyadic lane
cancellation. The compact branch deliberately retains logarithms of
the original word width before wide-aspect absorption. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.Search.Cross WMI.PivotCache.Rebase.Register
open WMI.GX.Net
noncomputable section
variable {r n N b H hgt τ shift cw Q q k : ℕ} {η time cost : ℝ}

def ordinaryCoefficient (q cw Q : ℕ) : ℝ :=
  200*(CrossingBill.numericalConstant q:ℝ)+20100+
    2660*((wordRank cw Q:ℝ)+1)*wordRatio cw Q

def compactCoefficient (q cw : ℕ) : ℝ :=
  200*(CrossingBill.numericalConstant q:ℝ)+20100+2660*(cw:ℝ)^2

def coefficientRate (A time : ℝ) := 2*A+32+200*time
def chargedFactor (A time : ℝ) := 2359404+3*coefficientRate A time
def ordinaryFactor (q cw Q : ℕ) (time : ℝ) := 2*chargedFactor (ordinaryCoefficient q cw Q) time
def compactFactor (q cw : ℕ) (time : ℝ) := chargedFactor (compactCoefficient q cw) time

theorem ordinary_coefficient (hb : b≤wordBits cw n) (scale : WMI.Search.Cross.Scale b shift)
    (hh : H=depth r n Q) (hr : 0<r) (hn : r≤n) (m : Full.Mode n r Q) :
    CrossingBill.coefficient q b shift (Lane.planes r) H≤ordinaryCoefficient q cw Q*L r^2 := by
  let lg := L r
  have log := L_ge r
  have L0 := L_pos r
  have L2 : lg≤lg^2 := by rw [pow_two];exact le_mul_of_one_le_right L0.le log
  have L3 : 1≤lg^2 := one_le_pow₀ log
  have H1 := (dyadic_fits hh hr hn m).1
  have U := ordinary_bits hr hn m hb
  have d := shift_rank scale U
  have ratio := ordinary_ratio hh hr hn m hb
  have rate := coefficient_log q b shift r H
  rw [show 2660*((shift:ℝ)+1)*b/(2:ℝ)^H=2660*(((shift:ℝ)+1)*((b:ℝ)/(2:ℝ)^H)) by ring] at rate
  have bits : ((r+2).log2:ℝ)≤lg := by unfold lg L logUnit;push_cast;linarith
  have A := mul_le_mul_of_nonneg_left (H1.trans L2) (by positivity : 0≤200*(CrossingBill.numericalConstant q:ℝ))
  have B := mul_le_mul_of_nonneg_left (bits.trans L2) (by norm_num : (0:ℝ)≤2100)
  have C := mul_le_mul d ratio (by positivity : 0≤(b:ℝ)/(2:ℝ)^H) (by have := L_pos r; positivity)
  have D := mul_le_mul_of_nonneg_left C (by norm_num : (0:ℝ)≤2660)
  have E := mul_le_mul_of_nonneg_left L3 (by norm_num : (0:ℝ)≤18000)
  unfold ordinaryCoefficient
  change _≤_*lg^2
  linarith only [rate,A,B,D,E]

theorem compact_coefficient (hb : b≤wordBits cw N) (scale : WMI.Search.Cross.Scale b shift) (hn : r≤N) :
    CrossingBill.coefficient q b shift (Lane.planes r) 0≤compactCoefficient q cw*L N^2 := by
  let lg := L N
  have log := L_ge N
  have L0 := L_pos N
  have L2 : lg≤lg^2 := by rw [pow_two];exact le_mul_of_one_le_right L0.le log
  have L3 : 1≤lg^2 := one_le_pow₀ log
  have d : (shift:ℝ)+1≤b := by exact_mod_cast shift_succ_le_bits scale
  have size : (b:ℝ)≤(cw:ℝ)*lg := by unfold lg L;exact_mod_cast hb
  have P : ((r+2).log2:ℝ)≤lg^2 := by
    have p : ((r+2).log2:ℝ)≤L r := by unfold L logUnit;push_cast;linarith
    exact p.trans ((log_mono hn).trans L2)
  have A := mul_le_mul_of_nonneg_left L3 (by positivity : 0≤200*(CrossingBill.numericalConstant q:ℝ))
  have B := mul_le_mul_of_nonneg_left P (by norm_num : (0:ℝ)≤2100)
  have C := mul_le_mul (d.trans size) size (by positivity : 0≤(b:ℝ))
    (by have := L_pos N; positivity)
  have D := mul_le_mul_of_nonneg_left C (by norm_num : (0:ℝ)≤2660)
  have E := mul_le_mul_of_nonneg_left L3 (by norm_num : (0:ℝ)≤18000)
  have rate := coefficient_log q b shift r 0
  simp only [Nat.cast_zero,zero_add,mul_one,pow_zero,div_one] at rate
  unfold compactCoefficient
  change _≤_*lg^2
  linarith only [rate,A,B,D,E]

private theorem residual_from_coefficient {Λ A R : ℝ} (pΛ : 1≤Λ) (pR : 1≤R)
    (ht : 0≤time)
    (bound : CrossingBill.coefficient q b shift (Lane.planes r) H≤A*Λ^2)
    (etaEq : (r:ℝ)^η=R) :
    residualLevel q b shift (Lane.planes r) H r time η≤coefficientRate A time*Λ^2*R := by
  have A0 : 0≤A := by
    have z : 0≤CrossingBill.coefficient q b shift (Lane.planes r) H := by
      unfold CrossingBill.coefficient
      positivity
    exact nonneg_of_mul_nonneg_left (z.trans bound) (by positivity : 0<Λ^2)
  have L2 : 1≤Λ^2 := one_le_pow₀ pΛ
  have a := mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤2)
  have b := le_mul_of_one_le_right (by positivity : 0≤2*A*Λ^2) pR
  have c := one_le_mul_of_one_le_of_one_le L2 pR
  have d := mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤32)
  have e : 32+168*R≤200*R := by linarith only [pR]
  have f := mul_le_mul_of_nonneg_left e ht
  have g := le_mul_of_one_le_left (by positivity : 0≤200*time*R) L2
  unfold residualLevel coefficientRate
  rw [etaEq]
  linarith only [a,b,d,f,g]

theorem norm_floor (hr : 0<r) (hτ : 0<τ) (lane : (2:ℝ)^H≤4*Real.sqrt r) :
    (n:ℝ)≤4*CrossingBill.norm r n τ (2^H) := by
  have z : (1:ℝ)≤Real.sqrt τ := Real.one_le_sqrt.mpr (by exact_mod_cast hτ)
  unfold CrossingBill.norm
  push_cast
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  have b := mul_le_mul_of_nonneg_left lane (by positivity : 0≤(n:ℝ))
  have c := le_mul_of_one_le_right (by positivity : 0≤(n:ℝ)*Real.sqrt r) z
  have q := mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ)≤4)
  linarith only [b,q,show (0:ℝ)≤r by positivity,show (0:ℝ)<r by exact_mod_cast hr]

theorem whole_envelope {Λ R A : ℝ} (pΛ : 1≤Λ) (pR : 1≤R) (ht : 0≤time)
    (hn : 0<n) (hr : 0<r) (hτ : 0<τ)
    (height : (hgt:ℝ)+1≤3*Λ) (lane : (2:ℝ)^H≤4*Real.sqrt r)
    (coef : CrossingBill.coefficient q b shift (Lane.planes r) H≤A*Λ^2)
    (etaEq : (r:ℝ)^η=R)
    (bill : cost≤65536*((hgt:ℝ)+1)^2*n+
      (hgt:ℝ)*residualLevel q b shift (Lane.planes r) H r time η*CrossingBill.norm r n τ (2^H)) :
    cost+5*(n:ℝ)+22≤chargedFactor A time*Λ^3*R*CrossingBill.norm r n τ (2^H) := by
  let B := CrossingBill.norm r n τ (2^H)
  have B0 : 0≤B := by unfold B CrossingBill.norm;positivity
  have a := norm_floor (n:=n) hr hτ lane
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have h0 : 0≤(hgt:ℝ)+1 := by positivity
  have h2 := pow_le_pow_left₀ h0 height 2
  rw [mul_pow] at h2
  norm_num at h2
  have h3 : Λ^2≤Λ^3*R := by
    have z : 0≤Λ^2 := by positivity
    have y := le_mul_of_one_le_right z pΛ
    rw [←pow_succ] at y
    exact y.trans (le_mul_of_one_le_right (by positivity) pR)
  have h4 : 1≤Λ^3*R := (one_le_pow₀ (n:=2) pΛ).trans h3
  have C : 65536*((hgt:ℝ)+1)^2*n≤2359296*Λ^3*R*B := by
    calc
      _ ≤ 65536*(9*Λ^2)*(4*B) := by
        gcongr
      _ = 2359296*Λ^2*B := by ring
      _ ≤ _ := by
        rw [show 2359296*Λ^3*R*B=2359296*(Λ^3*R)*B by ring]
        gcongr
  have z := residual_from_coefficient pΛ pR ht coef etaEq
  have zz : 0≤residualLevel q b shift (Lane.planes r) H r time η := by
    unfold residualLevel CrossingBill.coefficient
    positivity
  have hh : (hgt:ℝ)≤3*Λ := by linarith only [height]
  have M : (hgt:ℝ)*residualLevel q b shift (Lane.planes r) H r time η*B≤
      3*coefficientRate A time*Λ^3*R*B := by
    calc
      _ ≤ (3*Λ)*(coefficientRate A time*Λ^2*R)*B := by gcongr
      _ = _ := by ring
  have extra : 5*(n:ℝ)+22≤108*Λ^3*R*B := by
    have z : 0≤B := B0
    calc
      _ ≤ 27*(n:ℝ) := by linarith only [n1]
      _ ≤ 27*(4*B) := mul_le_mul_of_nonneg_left a (by norm_num)
      _ = 108*B := by ring
      _ ≤ _ := by
        rw [show 108*Λ^3*R*B=108*((Λ^3*R)*B) by ring]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left z h4) (by norm_num)
  unfold chargedFactor
  change _≤_*B
  change _≤65536*((hgt:ℝ)+1)^2*n+(hgt:ℝ)*residualLevel q b shift (Lane.planes r) H r time η*B at bill
  linarith only [bill,C,M,extra]

theorem ordinary_at (hb : b≤wordBits cw N) (scale : WMI.Search.Cross.Scale b shift)
    (hh : H=depth r N Q) (gh : hgt=Cuts.height r) (hr : 0<r) (hN : r≤N) (hn : 0<n)
    (m : Full.Mode N r Q) (hη : 0≤η) (ht : 0≤time) (hτ : 0<τ)
    (bill : cost≤65536*((hgt:ℝ)+1)^2*n+
      (hgt:ℝ)*residualLevel q b shift (Lane.planes r) H r time η*CrossingBill.norm r n τ (2^H)) :
    cost+5*(n:ℝ)+22≤ordinaryFactor q cw Q time*L r^3*
      ((n:ℝ)*Real.sqrt r*((r:ℝ)^η/Full.lanes N r Q))*Real.sqrt τ := by
  obtain ⟨_,cap,alignment⟩ := dyadic_fits hh hr hN m
  have P := Real.one_le_rpow (by exact_mod_cast hr : (1:ℝ)≤r) hη
  have U := whole_envelope (L_ge r) P ht hn hr hτ
    (height_rank gh) cap (ordinary_coefficient hb scale hh hr hN m) rfl bill
  have ln : 0<Full.lanes N r Q := by unfold Full.lanes;split;norm_num;exact L_pos N
  have rat : 1/(2:ℝ)^H≤2/Full.lanes N r Q := by
    refine (div_le_div_iff₀ (by positivity) ln).mpr ?_
    simpa only [one_mul] using alignment
  have z := mul_le_mul_of_nonneg_left rat
    (by positivity : 0≤(n:ℝ)*Real.sqrt r*Real.sqrt τ*(r:ℝ)^η)
  have E : (r:ℝ)^η*CrossingBill.norm r n τ (2^H)≤
      2*((n:ℝ)*Real.sqrt r*((r:ℝ)^η/Full.lanes N r Q))*Real.sqrt τ := by
    unfold CrossingBill.norm
    push_cast
    convert z using 1 <;> ring
  refine U.trans ?_
  have W := mul_le_mul_of_nonneg_left E
    (by have := L_pos r;unfold chargedFactor coefficientRate ordinaryCoefficient;positivity :
      0≤chargedFactor (ordinaryCoefficient q cw Q) time*L r^3)
  unfold ordinaryFactor
  convert W using 1 <;> ring

theorem compact (hb : b≤wordBits cw N) (scale : WMI.Search.Cross.Scale b shift)
    (gh : hgt=Cuts.height r) (hr : 0<r) (hn : r≤n) (ambient : r≤N)
    (hη : 0≤η) (ht : 0≤time) (hτ : 0<τ)
    (bill : cost≤65536*((hgt:ℝ)+1)^2*n+
      (hgt:ℝ)*residualLevel q b shift (Lane.planes r) 0 r time η*CrossingBill.norm r n τ 1) :
    cost+5*(n:ℝ)+22≤compactFactor q cw time*L N^3*
      ((n:ℝ)*Real.sqrt r*(r:ℝ)^η)*Real.sqrt τ := by
  have P := Real.one_le_rpow (by exact_mod_cast hr : (1:ℝ)≤r) hη
  have S : (hgt:ℝ)+1≤3*L N :=
    (height_rank gh).trans (mul_le_mul_of_nonneg_left (log_mono ambient) (by norm_num))
  have Q : (2:ℝ)^0≤4*Real.sqrt r := by
    have x := Real.one_le_sqrt.mpr (by exact_mod_cast hr : (1:ℝ)≤r)
    simp only [pow_zero]
    linarith only [x]
  have U := whole_envelope (L_ge N) P ht (hr.trans_le hn) hr hτ
    S Q (compact_coefficient hb scale ambient) rfl bill
  unfold compactFactor
  unfold CrossingBill.norm at U
  norm_num at U
  convert U using 1;ring

end
end WMI.Search.Build.TrialRate

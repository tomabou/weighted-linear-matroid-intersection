import WMI.CostProfileGroupDriver
import WMI.TensorSchurRestore

/-! Exact native grouped and precursor invoices. The word-width term
comes from actual division/gather scanning, and is paid by packet count. -/
namespace WMI.Cost.ProfileDriver.Groups
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.TensorPrune WMI.TensorPrune.Order
open WMI.PivotCache.IndexCopy (rectCost lineCost)
open WMI.PivotCache.FieldInit (span)

theorem log_packets {N r : ℕ} (hr : 0<r) (hrN : r≤N) :
    logUnit N≤3*Rows.parts N r.sqrt := by
  let L := r.sqrt
  let P := Rows.parts N L
  have hp : 0<L := Nat.sqrt_pos.mpr hr
  have cover : N≤P*L := parts_enough N L hp
  have sq : L*L≤r := by simpa only [pow_two] using Nat.sqrt_le' r
  have pl : L≤P := by
    by_contra! x
    exact (Nat.mul_lt_mul_of_pos_right x hp).not_ge (sq.trans hrN |>.trans cover)
  have sqP : N≤P*P := cover.trans (Nat.mul_le_mul_left _ pl)
  have ppos : 0<P := hp.trans_le pl
  have e₀ : N+2≤(P+1)^2 := by rw [pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
  have e₁ : (P+1)^2≤2^(2*P) := by
    rw [Nat.mul_comm 2 P,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self 2
  have e₂ : N+2<2^(2*P+1) := by
    have hpos := Nat.two_pow_pos (2*P)
    rw [pow_succ];omega
  have out : logUnit N≤2*P+1 := (Nat.log2_lt (by omega : N+2≠0)).mpr e₂
  change logUnit N≤3*P
  exact out.trans (by omega)

theorem prep_bill {q m k cap : ℕ} (hm : 0<m) (hk : k≤m) (hcap : m≤cap) :
    ABI.lowerTicks q m k cap≤(135+25*q)*(m*cap) := by
  have hC : 0<cap := hm.trans_le hcap
  have C₁ : cap≤m*cap := Nat.le_mul_of_pos_left _ hm
  have C₂ : k≤m*cap := hk.trans (Nat.le_mul_of_pos_right _ hC)
  have P : 1≤m*cap := hC.trans_le C₁
  have C₃ : k*cap≤m*cap := Nat.mul_le_mul_right _ hk
  have C₄ : m*k≤m*cap := Nat.mul_le_mul_left _ (hk.trans hcap)
  have A := Nat.mul_le_mul_left 83 P
  have A₁ := Nat.mul_le_mul_left 6 C₁
  have A₂ := Nat.mul_le_mul_left (23+6*q) C₂
  have A₃ := Nat.mul_le_mul_left (11+7*q) C₃
  have A₄ := Nat.mul_le_mul_left (8+8*q) C₄
  unfold ABI.lowerTicks rectCost lineCost TailRows.ticks Broadcast.ticks
  nlinarith only [A,A₁,A₂,A₃,A₄,show 0≤q*(m*cap) from Nat.zero_le _,
    show 0≤m*cap from Nat.zero_le _]

def precursorFee (b q m k : ℕ) :=
  ((15+7*q)*k+11)*(2*m)+(17*b+16)*k+
  AugmentBridge.bound q m k+GaussControl.bill k*k+53+SchurCoeffBridge.ticks m k+21

def precursorConstant (q : ℕ) := 650+14*q+8*span q

theorem precursor_bill {b q m k : ℕ} (hm : 0<m) (hk : k≤m) :
    precursorFee b q m k≤precursorConstant q*(m^3)+17*b*m := by
  have hschur := SchurCoeffBridge.bound m k
  have mk : k*k≤m*m := Nat.mul_le_mul hk hk
  have mk' : m*(k*k)≤m*(m*m) := Nat.mul_le_mul_left _ mk
  have mono :
      ((15+7*q)*k+11)*(2*m)+(17*b+16)*k+AugmentBridge.bound q m k+
          GaussControl.bill k*k+53+(21+37*m*k*k)+21 ≤
      ((15+7*q)*m+11)*(2*m)+(17*b+16)*m+AugmentBridge.bound q m m+
          GaussControl.bill m*m+53+(21+37*m*m*m)+21 := by
    unfold AugmentBridge.bound SelectLoop.ticks GaussControl.bill Augment.ticks
    gcongr
  have hc₀ : 1≤m^3 := Nat.one_le_pow _ _ hm
  have hc₁ : m≤m^3 := by simpa using Nat.pow_le_pow_right hm (show 1≤3 by decide)
  have hc₂ : m^2≤m^3 := Nat.pow_le_pow_right hm (by decide)
  have A := Nat.mul_le_mul_left 150 hc₀
  have B := Nat.mul_le_mul_left (8*span q) hc₀
  have D := Nat.mul_le_mul_left 194 hc₁
  have E := Nat.mul_le_mul_left 157 hc₂
  have G := Nat.mul_le_mul_left (14*q) hc₂
  have HH : ((15+7*q)*m+11)*(2*m)+(17*b+16)*m+AugmentBridge.bound q m m+
      GaussControl.bill m*m+53+(21+37*m*m*m)+21≤precursorConstant q*(m^3)+17*b*m := by
    unfold AugmentBridge.bound SelectLoop.ticks GaussControl.bill Augment.ticks precursorConstant
    nlinarith only [A,B,D,E,G,show 0≤m^3 from Nat.zero_le _]
  unfold precursorFee
  exact (Nat.add_le_add_right (Nat.add_le_add_left hschur _) _).trans (mono.trans HH)

noncomputable def mulFee (time α : ℝ) (m : ℕ) := ⌈time*(m:ℝ)^α⌉₊

theorem mul_fee_sound (time α : ℝ) (m : ℕ) :
    time*(m:ℝ)^α ≤ (mulFee time α m:ℝ) :=
  Nat.le_ceil _

theorem group_fee_uniform {q h k C : ℕ} {η time : ℝ}
    (hC : 0<C) (hη : 0≤η) (ht : 0≤time) (hk : k≤2^h) :
    (groupFee q (2^h) k ((2^h)^C) (mulFee time (1+(C:ℝ)+η/2) (2^h)):ℝ)+12 ≤
      (148+25*(q:ℝ)+(tariff q:ℝ)+time)*(2:ℝ)^((1+(C:ℝ)+η)*(h:ℝ)) := by
  let m : ℕ := 2^h
  let α : ℝ := 1+(C:ℝ)+η/2
  let β : ℝ := 1+(C:ℝ)+η
  let Z : ℝ := (2:ℝ)^(β*(h:ℝ))
  have mp : 0<m := Nat.two_pow_pos _
  have m0 : (1:ℝ)≤m := by exact_mod_cast mp
  have hβ : 0≤β := by unfold β;positivity
  have one : 1≤Z := Real.one_le_rpow (by norm_num) (mul_nonneg hβ (by positivity))
  have mC : m≤m^C := by simpa using Nat.pow_le_pow_right mp hC
  have seed : ABI.lowerTicks q m k (m^C)≤(135+25*q)*(m*(m^C)) := prep_bill mp hk mC
  have billed : (groupFee q m k (m^C) (mulFee time α m):ℝ)+12 ≤
      (135+25*(q:ℝ)+(tariff q:ℝ))*((m:ℝ)*(m:ℝ)^C) + time*(m:ℝ)^α+13 := by
    have bound : (mulFee time α m:ℝ)≤time*(m:ℝ)^α+1 :=
      (Nat.ceil_lt_add_one (by positivity : 0≤time*(m:ℝ)^α)).le
    have seed' : (ABI.lowerTicks q m k (m^C):ℝ)≤
        (135+25*(q:ℝ))*((m:ℝ)*(m:ℝ)^C) := by exact_mod_cast seed
    unfold groupFee
    push_cast
    nlinarith only [bound,seed']
  have zEq : Z=(m:ℝ)^β := by
    unfold Z m
    push_cast
    rw [mul_comm β]
    exact Real.rpow_natCast_mul (by norm_num) h β
  have A : (m:ℝ)*(m:ℝ)^C≤Z := by
    rw [zEq]
    calc
      _ = (m:ℝ)^(1+(C:ℝ)) := by
        rw [Real.rpow_add (zero_lt_one.trans_le m0),Real.rpow_one,Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le m0 (by unfold β;linarith)
  have B : (m:ℝ)^α≤Z := by
    rw [zEq]
    exact Real.rpow_le_rpow_of_exponent_le m0 (by unfold α β;linarith)
  have a := mul_le_mul_of_nonneg_left A (by positivity : 0≤135+25*(q:ℝ)+(tariff q:ℝ))
  have f := mul_le_mul_of_nonneg_left B ht
  nlinarith only [billed,a,f,one]

end WMI.Cost.ProfileDriver.Groups


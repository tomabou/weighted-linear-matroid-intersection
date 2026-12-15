import WMI.CostProfileGroupBoot

/-! Packet count in grouped multiplication includes a possibly short
last group. The exact integer ceiling bound gives the paper tariff. -/
namespace WMI.Cost.ProfileDriver.Groups
open WMI.RAM WMI.Packed WMI.TensorPrune.Order
variable {b r n h C : ℕ} {g : Layout}

theorem parts_real (n B : ℕ) (hB : 0 < B) :
    (Rows.parts n B:ℝ)≤(n:ℝ)/(B:ℝ)+1 := by
  have hp : Rows.parts n B*B≤n+B-1 := Nat.div_mul_le_self _ _
  have hp' : Rows.parts n B*B≤n+B := hp.trans (Nat.sub_le _ _)
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  calc
    _ ≤ ((n:ℝ)+(B:ℝ))/(B:ℝ) := (le_div_iff₀ hB').mpr (by exact_mod_cast hp')
    _ = _ := by rw [add_div,div_self hB'.ne']

theorem grouped_fee (P C h fee : ℕ) (A η : ℝ) (hA : 0≤A) (_hη : 0≤η)
    (bill : (fee:ℝ)+12≤A*(2:ℝ)^((1+(C:ℝ)+η)*(h:ℝ))) :
    (((fee+12)*Rows.parts P ((2^h)^C)+C+10:ℕ):ℝ) ≤
      A*(P:ℝ)*(2:ℝ)^((1+η)*(h:ℝ))+
      A*(2:ℝ)^((1+(C:ℝ)+η)*(h:ℝ))+(C:ℝ)+10 := by
  let Z : ℕ := (2^h)^C
  let a : ℝ := (2:ℝ)^((1+η)*(h:ℝ))
  let m : ℝ := (2:ℝ)^((1+(C:ℝ)+η)*(h:ℝ))
  have zp : 0<Z := Nat.pow_pos (Nat.two_pow_pos h)
  have zP : (0:ℝ)<Z := by exact_mod_cast zp
  have size := parts_real P Z zp
  have split : m=a*(Z:ℝ) := by
    unfold m a Z
    rw [show (1+(C:ℝ)+η)*(h:ℝ)=(1+η)*(h:ℝ)+(h:ℝ)*(C:ℝ) by ring,
      Real.rpow_add (by norm_num),Real.rpow_natCast_mul (by norm_num),Real.rpow_natCast]
    norm_cast
  have z : (0:ℝ)≤m := by unfold m;positivity
  have up : ((fee:ℝ)+12)*(Rows.parts P Z:ℝ) ≤ (A*m)*((P:ℝ)/(Z:ℝ)+1) :=
    (mul_le_mul_of_nonneg_right bill (by positivity)).trans (mul_le_mul_of_nonneg_left size (by positivity))
  have eq : (A*m)*((P:ℝ)/(Z:ℝ)+1)=A*(P:ℝ)*a+A*m := by
    rw [mul_add,mul_one]
    congr 1
    rw [split]
    field_simp
  have bound := up.trans eq.le
  push_cast
  exact add_le_add (add_le_add bound (show (C:ℝ)≤C from le_rfl)) le_rfl

theorem cap_fits (hz : 2^h≤2*(r*r)) (hn : r≤n)
    (hb : (n+2)^(3*C)<2^b) : ((2^h)^C)<2^b := by
  have B : 2*(r*r)≤(n+2)^3 := by
    have hr2 := Nat.mul_le_mul hn hn
    rw [pow_succ,pow_two]
    have ha : r*r≤(n+2)*(n+2) := hr2.trans (Nat.mul_le_mul (by omega) (by omega))
    have hh : 2*(r*r)≤(r*r)*(n+2) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact hh.trans (Nat.mul_le_mul_right _ ha)
  exact ((Nat.pow_le_pow_left (hz.trans B) C).trans_eq (by rw [pow_mul])).trans_lt hb

end WMI.Cost.ProfileDriver.Groups


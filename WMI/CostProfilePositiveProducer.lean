import WMI.CostProfileEmptyBranch

namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.Cost.Aspect WMI.TensorPrune WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q r n d : ℕ} {a : Problem F r n}

theorem empty_tariff (g : Layout) (fee : ℕ → ℕ) (A B η ν : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hη : 0≤η) (hν : 0≤ν) (h : ℕ)
    (hfee : (fee h:ℝ) ≤ A*(g.packets:ℝ)*(2:ℝ)^((1+η)*(h:ℝ))+B*(2:ℝ)^(ν*(h:ℝ))) :
    (feeWithEmpty g q fee h:ℝ) ≤
      (A+7*q)*(g.packets:ℝ)*(2:ℝ)^((1+η)*(h:ℝ))+(B+7)*(2:ℝ)^(ν*(h:ℝ)) := by
  let U := (2:ℝ)^((1+η)*(h:ℝ))
  let V := (2:ℝ)^(ν*(h:ℝ))
  have U₀ : (2:ℝ)^h≤U := by
    unfold U
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have V1 : 1≤V := Real.one_le_rpow (by norm_num) (mul_nonneg hν (by positivity))
  have UU := mul_le_mul_of_nonneg_left U₀ (by positivity : 0≤7*(q:ℝ)*(g.packets:ℝ))
  have pU : 0≤7*(q:ℝ)*(g.packets:ℝ)*U := by unfold U;positivity
  have pAU : 0≤A*(g.packets:ℝ)*U := by unfold U;positivity
  have pBV : 0≤B*V := by unfold V;positivity
  unfold feeWithEmpty
  push_cast [Empty.ticks,height_eq,rowWords]
  change max ((fee h:ℝ)+3) (7*((2:ℝ)^h*(g.packets*q))+5+2) ≤
    (A+7*q)*(g.packets:ℝ)*U+(B+7)*V
  apply max_le
  · change (fee h:ℝ) ≤ A*(g.packets:ℝ)*U+B*V at hfee
    nlinarith only [hfee,V1,pU]
  · nlinarith only [UU,V1,pAU,pBV]

def NonemptySupply (e : F ≃ Fin q) (b r n : ℕ) (pos : Cmd) (fee : ℕ → ℕ) (work : ℕ) :=
  ∀ h l, r*r≤2^h → 2^h<2*(r*r) →
    let v := Setup.layout q r n
    let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
    ∀ C : AnyAllocation e g b l (Boot.stack v q n (2^h)) h,
      NonemptyCore e g C pos fee work

theorem positive_producer (e : F ≃ Fin q) (P : Program) (expo c M p qB : ℕ)
    (pos : Cmd) (fee : ℕ → ℕ) (work : ℕ) (A B η ν : ℝ)
    (ha : a.admissible d) (native : NonemptySupply e b r n pos fee work)
    (hw : work≤(n+2)^c) (hTail : q+6+max c 5≤expo) (hRadix : Radix.sortExponent d≤expo)
    (hb : b=wordBits (Cold.factor P q d expo) n)
    (mode : WideFull.Mode n r qB)
    (hA : 0≤A) (hB : 0≤B) (hη : 0<η) (hν : 1<ν) (exp : 2*ν≤(qB:ℝ)+4)
    (hM : feeConstant (A+7*q) (B+29) η ν≤M)
    (feeFit : ∀ j, (fee j:ℝ) ≤
      A*(Rows.parts n (Nat.sqrt r):ℝ)*(2:ℝ)^((1+η)*(j:ℝ))+B*(2:ℝ)^(ν*(j:ℝ))) :
    WideOuter.Producer e a d b (producerCmd e d (emptyOrCore pos))
      (((M+nonResidualConstant e (Cold.factor P q d expo)+150*d+212:ℕ):ℝ)*
        L r^(p+1)*branch n r (p+1) (qB+4) η) := by
  let v := Setup.layout q r n
  let g₀ := Boot.layout v q n 1 0 0
  let charge := feeWithEmpty g₀ q fee
  have core : CoreSupply e b r n (emptyOrCore pos) charge work := by
    intro h l h₁ h₂ v' g C
    have rr := residual_room (l:=l) e P expo c hTail ha hb h₁ h₂ work hw
    have H : NonemptyCore e g C pos fee work := @native h l h₁ h₂ C
    -- Charge reads only packet count, unchanged by the allocation depth.
    exact @empty_or_core F _ b q h l _ g e C pos fee work rr H
  have tariff j : (charge j:ℝ)≤
      (A+7*q)*(Rows.parts n (Nat.sqrt r):ℝ)*(2:ℝ)^((1+η)*(j:ℝ))+
        (B+7)*(2:ℝ)^(ν*(j:ℝ)) :=
    empty_tariff g₀ fee A B η ν hA hB hη.le (by linarith) j (feeFit j)
  have hM' : feeConstant (A+7*q) (B+7+22) η ν≤M := by
    simpa only [show B+7+22=B+29 by ring] using hM
  exact @checked_producer F _ b q r n d a e P expo c M p qB (emptyOrCore pos) charge work
    (A+7*q) (B+7) η ν ha core hw hTail hRadix hb mode
    (by positivity) (by positivity) hη hν exp hM' tariff

end WMI.Cost.ProfileDriver


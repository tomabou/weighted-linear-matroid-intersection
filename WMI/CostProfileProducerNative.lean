import WMI.CostProfileResidualCore

/-! Wide producer connector: proof boundaries for the remaining native
residual lie entirely in its explicit per-node core contract and fee. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.Cost.Aspect WMI.TensorPrune
variable {F : Type} [Field F] {b q r n d : ℕ} {a : Problem F r n}

theorem placed_selector_branch (e : F ≃ Fin q) (residual : Cmd) (fee : ℕ → ℕ) (M c p qB : ℕ)
    (ha : a.admissible d) (R : SelectorRoom b q r n) (native : PlacedSupply e b r n residual fee)
    (hw : b≤c*logUnit n) (mode : WideFull.Mode n r qB) {η : ℝ} (hη : 0≤η)
    (res : ∀ h, r*r≤2^h → 2^h<2*(r*r) →
      (residualTree fee h:ℝ)≤(M:ℝ)*branch n r (p+1) (qB+4) η) :
    ProfileOrder.Selector e a d b (selectorCmd e residual)
      (((M+nonResidualConstant e c:ℕ):ℝ)*branch n r (p+1) (qB+4) η) := by
  apply placed_selector e residual fee _ ha R native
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


def CoreSupply (e : F ≃ Fin q) (b r n : ℕ) (core : Cmd) (fee : ℕ → ℕ) (work : ℕ) :=
  ∀ h l, r*r≤2^h → 2^h<2*(r*r) →
    let v := Setup.layout q r n
    let g := guardLayout (Boot.layout v q n (2^h) h (2^l)) q
    ∀ C : AnyAllocation e g b l (Boot.stack v q n (2^h)) h,
      ResidualCore e g C core fee work

def producerCmd (e : F ≃ Fin q) (d : ℕ) (core : Cmd) :=
  ProfileOrder.producerCode d (selectorCmd e (residualCmd q core))

theorem checked_producer (e : F ≃ Fin q) (P : Program) (expo c M p qB : ℕ)
    (core : Cmd) (fee : ℕ → ℕ) (work : ℕ) (A B η ν : ℝ)
    (ha : a.admissible d)
    (native : CoreSupply e b r n core fee work)
    (hw : work≤(n+2)^c) (hTail : q+6+max c 5≤expo) (hRadix : Radix.sortExponent d≤expo)
    (hb : b=wordBits (Cold.factor P q d expo) n)
    (mode : WideFull.Mode n r qB)
    (hA : 0≤A) (hB : 0≤B) (hη : 0<η) (hν : 1<ν) (exp : 2*ν≤(qB:ℝ)+4)
    (hM : feeConstant A (B+22) η ν≤M)
    (feeFit : ∀ j, (fee j:ℝ) ≤
      A*(Rows.parts n (Nat.sqrt r):ℝ)*(2:ℝ)^((1+η)*(j:ℝ))+B*(2:ℝ)^(ν*(j:ℝ))) :
    WideOuter.Producer e a d b (producerCmd e d core)
      (((M+nonResidualConstant e (Cold.factor P q d expo)+150*d+212:ℕ):ℝ)*
        L r^(p+1)*branch n r (p+1) (qB+4) η) := by
  have native' : PlacedSupply e b r n (residualCmd q core) (residualFee fee) := by
    intro h l h₁ h₂ v g C
    have room := residual_room (l:=l) e P expo c hTail ha hb h₁ h₂ work hw
    have coreOK : ResidualCore e g C core fee work := @native h l h₁ h₂ C
    exact @residual_contract F _ b q h l _ g e C core fee work room rfl coreOK
  have hv : b≤Cold.factor P q d expo * logUnit n := by rw [hb];rfl
  have room := selector_room e P expo (by omega) hRadix ha mode.2 hb
  have paid : ∀ h, r*r≤2^h → 2^h<2*(r*r) →
      (residualTree (residualFee fee) h:ℝ)≤(M:ℝ)*branch n r (p+1) (qB+4) η := by
    intro h h₁ h₂
    have feePlus j : (residualFee fee j:ℝ) ≤
        A*(Rows.parts n (Nat.sqrt r):ℝ)*(2:ℝ)^((1+η)*(j:ℝ))+(B+22)*(2:ℝ)^(ν*(j:ℝ)) := by
      unfold residualFee
      push_cast
      have hge : (1:ℝ)≤(2:ℝ)^(ν*(j:ℝ)) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) (by positivity))
      linarith [feeFit j]
    have big := residual_to_wide (residualFee fee) A (B+22) η ν p qB hA (by positivity) hη hν exp
      ha.1 ha.2.1 mode h₂ feePlus
    have zB : (0:ℝ)≤branch n r (p+1) (qB+4) η :=
      (by positivity : (0:ℝ)≤n).trans (Summary.Record.branch_ge _ _ ha.1 hη.le)
    exact big.trans (mul_le_mul_of_nonneg_right hM zB)
  have sel := @placed_selector_branch F _ b q r n d a e (residualCmd q core) (residualFee fee) M
    (Cold.factor P q d expo) p qB ha room native' hv mode η hη.le paid
  have sel' : ProfileOrder.Selector e a d b (selectorCmd e (residualCmd q core))
    (((M+nonResidualConstant e (Cold.factor P q d expo):ℕ):ℝ)*
      L r^(p+1)*branch n r (p+1) (qB+4) η) := by
    intro start s ord H ho
    obtain ⟨t,k,S,profilePtr,G,lab,run,hk,hS,rep,Lay⟩ := sel H ho
    let K : ℝ := ((M+nonResidualConstant e (Cold.factor P q d expo):ℕ):ℝ)
    let X := branch n r (p+1) (qB+4) η
    have hX : 0≤X := (by positivity : (0:ℝ)≤n).trans (Summary.Record.branch_ge _ _ ha.1 hη.le)
    have hL := one_le_pow₀ (L_ge r) (n:=p+1)
    have hK : 0≤K := by unfold K;positivity
    have h : K*X≤K*L r^(p+1)*X :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hL) hX
    exact ⟨t,k,S,profilePtr,G,lab,run,hk.trans h,hS,rep,Lay⟩
  exact @ProfileOrder.producer_paid F _ b q r n d a e ha P expo p qB
    (M+nonResidualConstant e (Cold.factor P q d expo)) hRadix hb
      (selectorCmd e (residualCmd q core)) η hη.le mode sel'

end WMI.Cost.ProfileDriver


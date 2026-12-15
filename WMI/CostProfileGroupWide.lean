import WMI.CostProfileGroupFee

/-! Choose the width exponent of the rectangular algorithm before
choosing the address exponent of its caller. Thus the lease proof
does not contain a circular choice of polynomial degree. -/
namespace WMI.Cost.ProfileDriver.Groups

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.TensorPrune WMI.TensorPrune.Order
open WMI.PivotCache.FieldInit (span)
variable {F : Type} [Field F] {q : ℕ}

theorem wide_family (e : F ≃ Fin q) {η : ℝ} (hη : 0<η) :
    ∃ C : ℕ, 0<C ∧ (∀ degree : ℕ,
      Call.Family e degree (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) (1+(C:ℝ)+η/2)) := by
  obtain ⟨C,hC,_,H⟩ := ReindexCost.accelerated F hη
  obtain ⟨_,v,z,_,hv,hz,seed⟩ := H 0
  refine ⟨C,hC,fun degree => Call.family (show (1:ℝ)≤1+(C:ℝ)+η/2 by have := Nat.cast_nonneg (α:=ℝ) C;linarith) ?_⟩
  have core : Relocate.Family e degree (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) (1+(C:ℝ)+η/2) :=
    Relocate.family e seed (by omega) (by positivity) (by omega) hz hv
      (fun _ _ _ _ _ hshape _ hh => DriveWidth.wide_shape hh hshape.1 hshape.2.1 hshape.2.2)
  exact core

def addrExponent (q C : ℕ) := (15*q+40)+5+C+(13+2*span q)+5
def roomExponent (q C space : ℕ) := C+space+(13+2*span q)+3*q+7

theorem lower_bank {N C w m k : ℕ} (hw : w≤(15*q+40)*(N+2)^5)
    (hm : m≤N+2) (hk : k≤m) :
    ABI.bankAt q w m k (m^C)≤(N+2)^(addrExponent q C) := by
  have hA : 15*q+40 ≤ (N+2)^(15*q+40) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hW := hw.trans (Nat.mul_le_mul_right ((N+2)^5) hA)
  rw [←pow_add] at hW
  exact ABI.bank_growth hW hm hk le_rfl

theorem alpha_bound {N C m k : ℕ} (hm : m≤N+2) (hk : k≤m) :
    m*k+k*m^C≤(N+2)^(addrExponent q C) := by
  let t := N+2
  have p₁ : m*k≤t^2 := by rw [pow_two];exact Nat.mul_le_mul hm (hk.trans hm)
  have p₂ : k*m^C≤t^(C+1) := by
    apply (Nat.mul_le_mul (hk.trans hm) (Nat.pow_le_pow_left hm C)).trans_eq
    rw [pow_succ']
  have p₃ : t^2≤t^(C+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have p₄ : t^(C+1)≤t^(C+2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ t^(C+2)+t^(C+2) := Nat.add_le_add (p₁.trans p₃) (p₂.trans p₄)
    _ ≤ t^(C+3) := by rw [←Nat.mul_two,pow_succ];exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold addrExponent;omega)

theorem local_height {N r j H qB : ℕ} (hr : 0<r) (wide : WMI.Cost.WideFull.Mode N r qB)
    (hH : 2^H<2*(r*r)) (hj : j<H) : height j≤N+2 := by
  have hrN : r^2<N :=
    (Nat.pow_le_pow_right hr (show 2≤3*(qB+4) by omega)).trans_lt wide.1
  have hh : 2^j < r^2 := by
    have H := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt hj)
    rw [pow_succ] at H
    rw [pow_two]
    omega
  rw [height_eq]
  omega

theorem wider_word {N b d E cw q : ℕ} {P : Program}
    (h : cw≤E) (hb : b=wordBits (WMI.Cold.factor P q d E) N) : wordBits cw N≤b := by
  rw [hb]
  unfold wordBits
  apply Nat.mul_le_mul_right _
  have m := Nat.le_max_right d E
  unfold WMI.Cold.factor
  omega

theorem family_code {C : ℕ} {α : ℝ} (e : F ≃ Fin q) (degree : ℕ)
    (K : Call.Family e degree (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) α) :
    ∃ cmd cw space time, 0<cw ∧ 0<time ∧
      (∀ z : Reg, 160≤z.val → z≠254 → Rows.saves z cmd=true) ∧
      ∀ {b N h base sp} {g : Layout}
        {M : Matrix (Fin (height (h+1))) (Fin g.columns) F}
        {Y : Matrix (Fin (height h)) (Fin g.columns) F},
        wordBits cw N≤b → height h≤N+2 →
        MultiplyGroup (b:=b) e g h ((height h)^C) N degree base sp ((N+2)^space)
          (mulFee time α (height h)) M Y cmd := by
  obtain ⟨cmd,cw,space,time,hcw,ht,save,run⟩ := K
  refine ⟨cmd,cw,space,time,hcw,ht,save,?_⟩
  intro b N h base sp g M Y hw hN s off rem I
  have Zp : 0<height h := by rw [height_eq];exact Nat.two_pow_pos h
  have shape : height h≤height h ∧ I.inner≤height h ∧
      min rem ((height h)^C) ≤ (height h)^C :=
    ⟨le_rfl,I.innerBound,min_le_right _ _⟩
  obtain ⟨t,k,ptr,step,he,_,hk,P⟩ :=
    (run N b (height h) I.alphabet I.X I.Z (height h) I.inner (min rem ((height h)^C))
      hw Zp hN I.alphaBound I.leftBound I.rightBound shape).2 s I.bank I.args I.bound
  have z := hk.trans (mul_fee_sound time α (height h))
  have z' : k+1≤mulFee time α (height h) := by exact_mod_cast z
  exact ⟨t,k,ptr,step,he,by omega,P⟩

end WMI.Cost.ProfileDriver.Groups


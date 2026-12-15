import WMI.CostWideOuter

/-!
# Uniform charge for the same conditional very-wide execution

The cold and final wrapper cost is linear in original n plus a polynomial
in r times the original digit length. The only n-dependent profile
tariff is explicit. No n log n charge is silently hidden in setup.
-/
namespace WMI.Cost.WideFull
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Aspect
open WMI.Cost.Trace WMI.Cost.Wide
noncomputable section

variable {F : Type} [Field F] {q b r n d k : ℕ} {a : Problem F r n}
variable {η ε : ℝ}

def Mode (n r q : ℕ) := r^(3*(q+4)) < n ∧ r ≤ n.log2*n.log2

theorem extra_nat (hr : 0<r) (hn : r ≤ n) (hk : k ≤ r^2) (d : ℕ) :
    WideOuter.extra r n d k ≤ 60*(d+3)*(n+logUnit n*r^4) := by
  have hL : 1 ≤ logUnit n := by unfold logUnit;omega
  have hp : 1 ≤ r^4 := Nat.one_le_pow _ _ hr
  have hr' : r^3 ≤ r^4 := Nat.pow_le_pow_right hr (by decide)
  have hrr : r^2 ≤ r^4 := Nat.pow_le_pow_right hr (by decide)
  have hz : (11*r+14)*k ≤ 25*r^4 := by
    calc
      _ ≤ (11*r+14)*r^2 := Nat.mul_le_mul_left _ hk
      _ = 11*r^3+14*r^2 := by ring
      _ ≤ _ := by omega
  have hlog : (First.top r n d).log2 ≤ lengthBits r n d := Nat.le_succ _
  have hl := lengthBits_le hn (d:=d)
  have hlog' : (First.top r n d).log2 ≤ (d+3)*logUnit n := hlog.trans hl
  have h₁ : d+22+15*n+8*r+17+16+1+(12*r+11) ≤ 60*(d+3)*n := by
    have hd := Nat.mul_le_mul_left d (hr.trans_le hn)
    nlinarith
  have h₂ : 4*(First.top r n d).log2+5*lengthBits r n d ≤ 9*(d+3)*logUnit n := by
    nlinarith
  have h₃ : 25*r^4+9*(d+3)*logUnit n ≤ 60*(d+3)*logUnit n*r^4 := by
    have hf := Nat.mul_le_mul_left 25 (Nat.le_mul_of_pos_left (r^4) (show 0<(d+3)*logUnit n by positivity))
    have hg := Nat.mul_le_mul_left (9*(d+3)*logUnit n) hp
    nlinarith
  unfold WideOuter.extra Gather.clocks LiftOutput.clocks
  nlinarith

theorem base (mode : Mode n r q) (hr : 0<r) (hn : r≤n) (hk : k ≤ r^2) (p d : ℕ)
    (hη : 0≤η) :
    (WideOuter.extra r n d k:ℝ) ≤ 120*((d:ℝ)+3)*L r^(p+1)*branch n r (p+1) (q+4) η := by
  have h₁ : (WideOuter.extra r n d k:ℝ) ≤ 60*((d:ℝ)+3)*(n+L n*(r:ℝ)^4) := by
    unfold L
    exact_mod_cast extra_nat hr hn hk d
  have hlr := L_pos r
  have hb' : (n:ℝ) ≤ branch n r (p+1) (q+4) η := WMI.Cost.Summary.Record.branch_ge _ _ hr hη
  have hc : L n*(r:ℝ)^4 ≤ branch n r (p+1) (q+4) η := by
    unfold branch
    rw [ite_eq_right (not_le_of_gt mode.1),ite_eq_right (not_lt_of_ge mode.2)]
    exact (WMI.Cost.Summary.Record.reduced_extra (q:=q) p hr hn).trans
      (le_add_of_nonneg_left (by positivity))
  have h₂ : (n:ℝ)+L n*(r:ℝ)^4 ≤ 2*branch n r (p+1) (q+4) η := by linarith
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 60*(d+3)))
  have h₄ := le_mul_of_one_le_left (le_trans (by positivity) hb')
    (one_le_pow₀ (L_ge r) (n:=p+1))
  linarith [mul_le_mul_of_nonneg_left h₄ (by positivity : (0:ℝ) ≤ 120*(d+3))]

theorem bill (ha : a.admissible d) (mode : Mode n r q) {keep : Finset (Fin n)}
    (hk : keep.card ≤ r^2) (c : Wide.Chain a keep d (lengthBits r n d) (seed keep ha))
    (hη : η ≤ 1/2) (p : ℕ) :
    L r^p * c.bill η ≤ 1144*((d:ℝ)+3)*L r^(p+1)*branch n r (p+1) (q+4) η := by
  have hlr := L_pos r
  have h₁ := c.reduced_bill ha hk hη
  have h₂ : L n * (r:ℝ)^4 ≤ branch n r (p+1) (q+4) η := by
    unfold branch
    rw [ite_eq_right (not_le_of_gt mode.1),ite_eq_right (not_lt_of_ge mode.2)]
    exact (WMI.Cost.Summary.Record.reduced_extra (q:=q) p ha.1 ha.2.1).trans
      (le_add_of_nonneg_left (by positivity))
  calc
    _ ≤ L r^p * (1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 1144*((d:ℝ)+3)*L r^(p+1)*(L n*(r:ℝ)^4) := by rw [pow_succ];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- Profile construction and the reduced scale have separate explicit
tariffs; never read this as a proof either one has been implemented. -/
theorem compiled {Q : ℕ} (e : F ≃ Fin Q) (hη : 0≤η) (hη' : η ≤ 1/2)
    (hε : 2*η<ε) (d p q M B scratchExtra : ℕ) (profile scale : Cmd) :
    let code := compile (WideOuter.code d profile scale)
    let cword := factor code Q d (d+6+scratchExtra)
    0 < cword ∧ ∃ C : ℕ, 0<C ∧ ∀ r n : ℕ, ∀ a : Problem F r n, ∀ ha : a.admissible d,
      Mode n r q →
      let b := wordBits cword n
      let data := inputWords e a
      WideOuter.Producer e a d b profile
        ((B:ℝ)*L r^(p+1)*branch n r (p+1) (q+4) η) →
      WideOuter.Kernel e ha b scale η ((M:ℝ)*L r^p) →
      legalCode b code ∧ data.length ≤ 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
      ∃ k t ans, run code k (word b 0) (Contract.initial data) = some t ∧
        Contract.output b r n t ans ∧ a.correct ans ∧ (k:ℝ) ≤ (C:ℝ)*n*(r:ℝ)^(3/2+ε) := by
  intro code cword
  let A := (120+1144*(M:ℝ))*((d:ℝ)+3)+B
  obtain ⟨D,hD,h⟩ := all_aspects (p+1) (q+4) hη hε A (by unfold A; positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt D
  refine ⟨factor_pos _ _ _ _,C,by exact_mod_cast hD.trans hC,?_⟩
  intro r n a ha mode b data prod ker
  obtain ⟨legal,len,values,t,k,keep,c,hr,ho,hv,hk,hclock⟩ :=
    WideOuter.compiled ha e profile scale scratchExtra η _ _ prod ker
  refine ⟨legal,len.le,values,k,t,c.answer,hr,ho,hv,hclock.trans ?_⟩
  have he := base mode ha.1 ha.2.1 hk p d hη
  have hb := mul_le_mul_of_nonneg_left (bill ha mode hk c hη' p) (Nat.cast_nonneg (α := ℝ) M)
  have hh := h r n ha.1 ha.2.1
  have hu : D * n * (r:ℝ)^(3/2+ε) ≤ (C:ℝ)*n*(r:ℝ)^(3/2+ε) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.le (by positivity)) (by positivity)
  refine le_trans ?_ (hh.trans hu)
  unfold A
  linarith

end
end WMI.Cost.WideFull


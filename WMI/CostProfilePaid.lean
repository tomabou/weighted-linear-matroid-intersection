import WMI.CostProfileProducer

/-!
# The wide selector budget includes all sorting and label remapping

The fast tensor selector may be proved in its usual all-aspect envelope.
The already checked sorting and lifting are absorbed in that same
envelope with explicit constant, without adding n log n.
-/
namespace WMI.Cost.ProfileOrder
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Aspect

noncomputable section
variable {F : Type} [Field F] {b Q r n d : ℕ} {a : Problem F r n} {e : F → Fin Q}

theorem overhead (hr : 0<r) (hn : r ≤ n) (d p q : ℕ) {η : ℝ} (hη : 0≤η)
    (mode : WideFull.Mode n r q) :
    (Radix.sortClocks n d:ℝ)+(clocks (r^2):ℝ) ≤
      (150*(d:ℝ)+212)*L r^(p+1)*branch n r (p+1) (q+4) η := by
  let B := branch n r (p+1) (q+4) η
  have hsort : (Radix.sortClocks n d:ℝ) ≤ (150*(d:ℝ)+200)*n := by
    exact_mod_cast Radix.sortClocks_le (hr.trans_le hn) d
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hcost : (clocks (r^2):ℝ) ≤ 12*(r:ℝ)^2 := by
    unfold clocks
    push_cast
    nlinarith
  have hB : (n:ℝ) ≤ B := Summary.Record.branch_ge _ _ hr hη
  have hB₀ : 0 ≤ B := (by positivity : (0:ℝ) ≤ n).trans hB
  have hB₁ : (r:ℝ)^2 ≤ B := by
    have h₁ : (r:ℝ)^2 ≤ (r:ℝ)^4 := pow_le_pow_right₀ hr' (by decide)
    have h₂ := Summary.Record.reduced_extra (q:=q) p hr hn
    have h₃ : L n*(r:ℝ)^4 ≤ B := by
      unfold B branch
      rw [ite_eq_right (not_le_of_gt mode.1),ite_eq_right (not_lt_of_ge mode.2)]
      exact h₂.trans (le_add_of_nonneg_left (by positivity))
    exact h₁.trans ((le_mul_of_one_le_left (by positivity) (L_ge n)).trans h₃)
  have hA : (Radix.sortClocks n d:ℝ)+(clocks (r^2):ℝ) ≤ (150*(d:ℝ)+212)*B := by
    linarith [mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ 150*(d:ℝ)+200)]
  refine hA.trans ?_
  have g := le_mul_of_one_le_left hB₀ (one_le_pow₀ (L_ge r) (n:=p+1))
  simpa only [B,mul_assoc] using mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ 150*(d:ℝ)+212)

/-- Increasing the budget is just monotonicity, no re-running the
selector or changing its output. -/
theorem producer_paid (ha : a.admissible d) (program : Program) (expo p q M : ℕ)
    (he : Radix.sortExponent d ≤ expo) (hb : b = wordBits (Cold.factor program Q d expo) n)
    {sieve : Cmd} {η : ℝ} (hη : 0 ≤ η) (mode : WideFull.Mode n r q)
    (hs : Selector e a d b sieve ((M:ℝ)*L r^(p+1)*branch n r (p+1) (q+4) η)) :
    WideOuter.Producer e a d b (producerCode d sieve)
      (((M+150*d+212:ℕ):ℝ)*L r^(p+1)*branch n r (p+1) (q+4) η) := by
  intro s h
  obtain ⟨t,l,S,P,G,lab,hv,hs',hk,hrep,hp⟩ := producer (e:=e) ha program expo he hb hs (s:=s) h
  have hh := overhead ha.1 ha.2.1 d p q hη mode
  refine ⟨t,l,S,P,G,lab,hv,?_,hk,hrep,hp⟩
  push_cast
  linarith

end
end WMI.Cost.ProfileOrder


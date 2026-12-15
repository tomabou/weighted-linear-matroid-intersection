import WMI.CostWideFull

/-! A separate, honest tariff for the compact algorithm: fixed
polynomial rank overhead and global-word logarithms are paid using
the actual very-wide cutoff. No such tariff is used on full inputs. -/
namespace WMI.Cost.WideFull
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Aspect WMI.Cost.Wide WMI.Cost.Trace
noncomputable section

theorem log_mono {r n : ℕ} (hn : r≤n) : L r≤L n := by
  have B : r+2<2^((n+2).log2+1) := (show r+2≤n+2 by omega).trans_lt Nat.lt_log2_self
  have C := (Nat.log2_lt (by omega : r+2≠0)).mpr B
  unfold L logUnit
  exact_mod_cast (show (r+2).log2+1≤(n+2).log2+1 by omega)

theorem cost_poly (p : ℕ) :
    ∃ A : ℝ, 0<A ∧ ∀ {n r q j : ℕ}, 0<r → r≤n → Mode n r q → j≤q+4 →
      ((r:ℝ)^j * L n^p)≤A*n := by
  obtain ⟨A,hA,Z⟩ := log_power (by norm_num : 0<(1:ℝ)/3) p
  refine ⟨A,hA,?_⟩
  intro n r q j hr hn wide hq
  have N := hr.trans_le hn
  have hp : r^(3*j)<n := (Nat.pow_le_pow_right hr (by omega)).trans_lt wide.1
  have h := aux_le N hp (Z n N)
  unfold aux at h
  have up : (1:ℝ)≤(n:ℝ)^((1:ℝ)/3) :=
    Real.one_le_rpow (by exact_mod_cast N) (by norm_num)
  have B : 0≤(r:ℝ)^j*L n^p := by have := L_pos n;positivity
  have I := le_mul_of_one_le_left B up
  rw [←mul_assoc] at I
  exact I.trans h

variable {F : Type} [Field F] {n r d q : ℕ} {a : Problem F r n} {η : ℝ}

theorem bill_poly (p : ℕ) :
    ∃ A : ℝ, 0<A ∧ ∀ (ha : a.admissible d) {keep : Finset (Fin n)}
      (c : Wide.Chain a keep d (lengthBits r n d) (seed keep ha))
      (_wide : Mode n r q) (_hk : keep.card≤r^2) (_hη : η≤1/2) {j : ℕ} (_hj : j≤q),
      ((r:ℝ)^j * L n^p) * c.bill η ≤ A*((d:ℝ)+3)*n := by
  obtain ⟨A,hA,Z⟩ := cost_poly (p+2)
  refine ⟨1144*A,by positivity,?_⟩
  intro ha keep c wide hk hη j hj
  have hr := ha.1
  have hn := ha.2.1
  have hN := L_pos n
  have hrL := L_pos r
  have D := log_mono hn
  have B := c.reduced_bill ha hk hη
  have R := Z hr hn wide (show j+4≤q+4 by omega)
  calc
    _ ≤ ((r:ℝ)^j * L n^p) * (1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4) :=
      mul_le_mul_of_nonneg_left B (by positivity)
    _ ≤ ((r:ℝ)^j * L n^p) * (1144*((d:ℝ)+3)*L n*L n*(r:ℝ)^4) := by gcongr
    _ = (1144*((d:ℝ)+3))*((r:ℝ)^(j+4)*L n^(p+2)) := by rw [pow_add,pow_add];ring
    _ ≤ (1144*((d:ℝ)+3))*(A*n) := mul_le_mul_of_nonneg_left R (by positivity)
    _ = _ := by ring

theorem bill_poly_uniform (F : Type) [Field F] (p : ℕ) :
    ∃ A : ℝ, 0<A ∧ ∀ {n r d q : ℕ} {a : Problem F r n} {η : ℝ}
      (ha : a.admissible d) {keep : Finset (Fin n)}
      (c : Wide.Chain a keep d (lengthBits r n d) (seed keep ha))
      (_wide : Mode n r q) (_hk : keep.card≤r^2) (_hη : η≤1/2) {j : ℕ} (_hj : j≤q),
      ((r:ℝ)^j * L n^p) * c.bill η ≤ A*((d:ℝ)+3)*n := by
  obtain ⟨A,hA,Z⟩ := cost_poly (p+2)
  refine ⟨1144*A,by positivity,?_⟩
  intro n r d q a η ha keep c wide hk hη j hj
  have hr := ha.1
  have hn := ha.2.1
  have hN := L_pos n
  have hrL := L_pos r
  have D := log_mono hn
  have B := c.reduced_bill ha hk hη
  have R := Z hr hn wide (show j+4≤q+4 by omega)
  calc
    _ ≤ ((r:ℝ)^j * L n^p) * (1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4) :=
      mul_le_mul_of_nonneg_left B (by positivity)
    _ ≤ ((r:ℝ)^j * L n^p) * (1144*((d:ℝ)+3)*L n*L n*(r:ℝ)^4) := by gcongr
    _ = (1144*((d:ℝ)+3))*((r:ℝ)^(j+4)*L n^(p+2)) := by rw [pow_add,pow_add];ring
    _ ≤ (1144*((d:ℝ)+3))*(A*n) := mul_le_mul_of_nonneg_left R (by positivity)
    _ = _ := by ring

end
end WMI.Cost.WideFull


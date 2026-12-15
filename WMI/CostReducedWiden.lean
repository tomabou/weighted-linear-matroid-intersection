import WMI.CostUnifiedPoly

/-! Widening a compiled compact rate changes no bytecode, trace, or
output representation. The concrete compact width is at most twice
rank squared, and the word-bit factor still uses the original n. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Wide WMI.Cost.Trace
noncomputable section

variable {F : Type} [Field F] {q b r n d : ℕ} {a : Problem F r n}
variable {e : F → Fin q} {η α β : ℝ} {ha : a.admissible d} {code : Cmd}

theorem ledger_pos {k : ℕ} {keep : Finset (Fin n)} {m : Current a keep d (k+1)}
    (R : Wide.Round m) (η : ℝ) : 0≤ledger R.buffers ((r:ℝ)^η) := by
  have mass : 0≤R.steps.scale.mass := by
    unfold WMI.Cost.Scale.mass WMI.Cost.Epochs.mass
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  unfold ledger workEvents
  positivity

noncomputable def widen (K : Enough.Kernel e ha b code η α) (H : α≤β) :
    Enough.Kernel e ha b code η β where
  Ready := K.Ready
  start := K.start
  step := by
    intro keep lab i m s H₀ cnt
    obtain ⟨t,c,R,E,count,state,fee⟩ := K.step H₀ cnt
    exact ⟨t,c,R,E,count,state,fee.trans (mul_le_mul_of_nonneg_right H (ledger_pos R η))⟩
  finish := K.finish

theorem rate_lift {k p j W M h : ℕ} {s : ℝ} (hr : 2≤r) (rk : r≤n) (hk : k≤r^2)
    (wb : b=wordBits W n)
    (X : s≤(M:ℝ)*((k+r+1:ℕ):ℝ)^j*((b+1:ℕ):ℝ)^p) :
    102*L r*s+h≤WMI.Cost.UnifiedPoly.compactTariff (102*M*2^j*(W+1)^p+h) (2*j) (p+1) n r := by
  have logpos : (0:ℝ)<L n := L_pos n
  have l : (1:ℝ)≤L n := L_ge n
  have m : L r≤L n := WMI.Cost.WideFull.log_mono rk
  have hr₁ : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
  have rb : r+1≤r^2 := by
    have := Nat.mul_le_mul_right r hr
    simp only [pow_two]
    omega
  have w : ((k+r+1:ℕ):ℝ)≤2*(r:ℝ)^2 := by exact_mod_cast (show k+r+1≤2*r^2 by omega)
  have bw : ((b+1:ℕ):ℝ)≤(W+1:ℕ)*L n := by
    rw [wb,wordBits]
    change _≤((W+1:ℕ):ℝ)*(((n+2).log2+1:ℕ):ℝ)
    have a : 0 < (n+2).log2+1 := by omega
    have b := Nat.le_mul_of_pos_right 1 a
    exact_mod_cast (show W*((n+2).log2+1)+1≤(W+1)*((n+2).log2+1) by rw [Nat.add_mul];omega)
  have P := pow_le_pow_left₀ (by positivity : 0≤((k+r+1:ℕ):ℝ)) w j
  have Q := pow_le_pow_left₀ (by positivity : 0≤((b+1:ℕ):ℝ)) bw p
  have upper : 102*L r*s≤(102*M*2^j*(W+1)^p:ℕ)*((r:ℝ)^(2*j)*L n^(p+1)) := by
    calc
      _ ≤ 102*L r*((M:ℝ)*((k+r+1:ℕ):ℝ)^j*((b+1:ℕ):ℝ)^p) :=
        mul_le_mul_of_nonneg_left X (by have := L_ge r;positivity)
      _ ≤ 102*L n*((M:ℝ)*(2*(r:ℝ)^2)^j*(((W+1:ℕ):ℝ)*L n)^p) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left m (by norm_num))
          (mul_le_mul (mul_le_mul_of_nonneg_left P (by positivity)) Q (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by push_cast [mul_pow,pow_mul,pow_succ];ring
  have low : 1≤(r:ℝ)^(2*j)*L n^(p+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr₁) (one_le_pow₀ l)
  have y := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) h) low
  unfold WMI.Cost.UnifiedPoly.compactTariff
  rw [Nat.cast_add,add_mul]
  exact add_le_add upper y

end
end WMI.Cost.WideOuter.Reduced.Lifecycle


import WMI.TensorGrowth

/-!
# Absorbing the full charged digit-permutation cost in the exponent margin

The uniform program may spend a quadratic polynomial in recursion depth per
padded cell. The bound below is global for all powers, not an asymptotic
only eventually condition. The finite seed has strict exponent slack.
-/
namespace WMI.Packed.ReindexCost

theorem square_overhead {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n:ℝ)+1)^2*a^n ≤ C*b^n := by
  let θ := b/a
  have ht : 1 < θ := (lt_div_iff₀ ha).2 (by simpa using hab)
  let δ := θ-1
  have hd : 0 < δ := by unfold δ; linarith
  let N := ⌈3/δ⌉₊
  let C := ((N:ℝ)+2)^2
  have hn : 3 ≤ δ*(N:ℝ) := by
    have h := (div_le_iff₀ hd).1 (Nat.le_ceil (3/δ))
    simpa [mul_comm] using h
  have cpos : 0 < C := by unfold C; positivity
  have H (n : ℕ) : ((n:ℝ)+1)^2 ≤ C*θ^n := by
    induction n with
    | zero =>
      simpa [C] using (pow_le_pow_left₀ (show 0 ≤ (1:ℝ) by norm_num)
        (show (1:ℝ) ≤ (N:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) N]) 2)
    | succ n ih =>
      by_cases hn' : n ≤ N
      · have h' : ((n:ℝ)+2)^2 ≤ C := by
          unfold C
          exact pow_le_pow_left₀ (by positivity) (by
            have hge : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn'
            linarith) _
        apply ((show ((n.succ:ℕ):ℝ)+1=(n:ℝ)+2 by push_cast; ring) ▸ h').trans
        simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ ht.le) cpos.le
      · have hl : (N:ℝ) ≤ (n:ℝ)+1 := by
          have hk : N ≤ n := by omega
          have hk' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hk
          linarith
        have hs : 3 ≤ δ*((n:ℝ)+1) := hn.trans (mul_le_mul_of_nonneg_left hl hd.le)
        have hmul := mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℝ)+1 by positivity)
        have hbnd : ((n:ℝ)+2)^2 ≤ θ*((n:ℝ)+1)^2 := by
          dsimp [δ] at hmul
          nlinarith [Nat.cast_nonneg (α:=ℝ) n]
        calc
          _ = ((n:ℝ)+2)^2 := by push_cast; ring
          _ ≤ θ*((n:ℝ)+1)^2 := hbnd
          _ ≤ θ*(C*θ^n) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = C*θ^(n+1) := by rw [pow_succ]; ring
  refine ⟨C,cpos,fun n => ?_⟩
  have H' := mul_le_mul_of_nonneg_right (H n) (pow_nonneg ha.le n)
  have hd' : θ*a=b := div_mul_cancel₀ b ha.ne'
  rwa [mul_assoc,← mul_pow,hd'] at H'

open WMI.TensorSeeds
variable {F : Type} [Field F] {i j k r m : ℕ} {s : ℝ}

theorem padded (hkern : Kernel F i j k r) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hr : 0 < r) (hm : 2 ≤ m) (hs : 0 ≤ s) (hg : (r:ℝ) < (m:ℝ)^s) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ h : ℕ,
      u ≤ m^h ∧ m^h < m*u ∧
      (work i j k r h:ℝ)+((h:ℝ)+1)^2*(r:ℝ)^h ≤ D*(u:ℝ)^s := by
  obtain ⟨C,hC,hw⟩ := bounded hkern hi hj hk hg
  obtain ⟨E,hE,hx⟩ := square_overhead (show 0 < (r:ℝ) by exact_mod_cast hr) hg
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨(C+E)*(m:ℝ)^s,by positivity,fun u hu => ?_⟩
  obtain ⟨h,h₀,h₁⟩ := pad hm hu
  refine ⟨h,h₀,h₁,?_⟩
  have he : ((m:ℝ)^s)^h = ((m:ℝ)^h)^s := by
    rw [← Real.rpow_natCast_mul hpos.le,mul_comm,Real.rpow_mul_natCast hpos.le]
  have H := add_le_add (hw h) (hx h)
  rw [he,← add_mul] at H
  apply H.trans
  rw [mul_assoc,← Real.mul_rpow hpos.le (Nat.cast_nonneg u)]
  apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hs) (by positivity)
  exact_mod_cast h₁.le

def ReindexedKernel (F : Type) [Field F] (i j k r b : ℕ) (s : ℝ) : Prop :=
  Kernel F i j k r ∧
  ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ h : ℕ,
    u ≤ b^h ∧ b^h < b*u ∧
    (work i j k r h:ℝ)+((h:ℝ)+1)^2*(r:ℝ)^h ≤ D*(u:ℝ)^s

theorem accelerated (F : Type) [Field F] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 ∧ ∀ minimum : ℕ,
      (∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧ 2 ≤ r ∧
        ReindexedKernel F (m^2) (m^2) m r (m^2) (2+η/2)) ∧
      (∃ m r : ℕ, minimum < m ∧ 2 ≤ m ∧ 2 ≤ r ∧
        ReindexedKernel F m (m^C) m r m (1+(C:ℝ)+η/2)) := by
  obtain ⟨C,hc,hw,ht⟩ := recipes F hη
  refine ⟨C,hc,hw,fun minimum => ?_⟩
  obtain ⟨⟨m,r,hm,h₂,hk,hg⟩,⟨v,z,hv,h₃,hl,hg'⟩⟩ := ht minimum
  have mp : 0 < m := by omega
  have vp : 0 < v := by omega
  have hbase : 2 ≤ m^2 := (show 2 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left h₂ _)
  have hMax : max (m^2*m^2) (max (m^2*m) (m^2*m)) ≤ r := area hk (by positivity) (by positivity) mp
  have hm4 := (Nat.mul_le_mul hbase hbase).trans ((Nat.le_max_left _ _).trans hMax)
  have hR : 2 ≤ r := by omega
  have hMz : max (v*v^C) (max (v*v) (v^C*v)) ≤ z := area hl vp (by positivity) vp
  have hzz := (Nat.mul_le_mul h₃ h₃).trans ((Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hMz))
  have hZ : 2 ≤ z := by omega
  refine ⟨⟨m,r,hm,h₂,hR,hk,padded hk (by positivity) (by positivity) mp (by omega)
    hbase (by positivity) ?_⟩,
    ⟨v,z,hv,h₃,hZ,hl,padded hl vp (by positivity) vp (by omega) h₃ (by positivity) hg'⟩⟩
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg m),
    show ((2 : ℕ):ℝ) * (2 + η / 2) = 4 + η by push_cast; ring]
  exact hg

end WMI.Packed.ReindexCost


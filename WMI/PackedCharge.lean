import WMI.PackedLeaf
import WMI.PackedTransform
import WMI.TensorGrowth

/-!
# Charging a level-order tensor tape producer

The two execution directions of `Walk` visit precisely the same pairs
(prefix depth, suffix depth), in reverse order.  We charge their summed
map costs at each pair against the scalar recurrence `TensorSeeds.work`,
including the cost of recomputing the geometric bank sizes.  This section
uses only a numerical bound on the callbacks.  Supplying the actual code
and proving its register and memory invariants is a separate obligation.
-/
namespace WMI.Packed.Schedule
open WMI.TensorSeeds WMI.Packed.Walk WMI.Packed.Transform
variable {i j k r K : ℕ} {dc ac : ℕ → ℕ → ℕ}

private theorem reverse_toll (c : ℕ → ℕ → ℕ) (d n : ℕ) :
    upToll c (d+n) 0 + 1 = downToll c d n + upToll c d n := by
  induction n generalizing d with
  | zero => simp [downToll,Nat.add_comm]
  | succ n ih =>
    rw [show d+(n+1) = (d+1)+n by omega,ih,upToll,downToll]
    omega

theorem same_toll (c : ℕ → ℕ → ℕ) (h : ℕ) :
    upToll c h 0 = downToll c 0 h := by
  simpa only [Nat.zero_add,upToll,Nat.add_right_cancel_iff] using reverse_toll c 0 h

theorem map_le (rows : ℕ) {terms n : ℕ} (ht : 0 < terms) (hn : 0 < n) :
    mapCost rows terms n ≤ 95*rows*terms*n := by
  have h₀ := Nat.mul_pos ht hn
  have h₁ : terms ≤ terms*n := by simpa using Nat.mul_le_mul_left terms hn
  have h₂ : n ≤ terms*n := by simpa using Nat.mul_le_mul_right n ht
  unfold mapCost
  calc
    _ ≤ rows*(95*(terms*n)) := Nat.mul_le_mul_left _ (by
       rw [Nat.mul_add terms,Nat.mul_left_comm terms 38,Nat.mul_comm terms 23]; omega)
    _ = _ := by ring

def Aligned (i j k r K : ℕ) (dc ac : ℕ → ℕ → ℕ) : Prop :=
  ∀ d e, dc d e + ac d e ≤ 3*(60+4*d+12*e)+r^d*(3*(K+4)+
    mapCost r (i*k) ((i*k)^e) + mapCost r (j*k) ((j*k)^e) +
    mapCost (i*j) r ((i*j)^e))

private theorem level (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hr : 2 ≤ r) (ha : Aligned i j k r K dc ac) (d e : ℕ) :
    8+dc d e+ac d e ≤ 188*(d+e+1) + (3*(K+4)+95)*r^d*
      (2*r*((i*k)^(e+1)+(j*k)^(e+1)+(i*j)^(e+1))) := by
  have hr' : 0 < r := by omega
  have h₁ := map_le r (show 0 < i*k by positivity) (show 0 < (i*k)^e by positivity)
  have h₂ := map_le r (show 0 < j*k by positivity) (show 0 < (j*k)^e by positivity)
  have h₃ := map_le (i*j) hr' (show 0 < (i*j)^e by positivity)
  let a := r*((i*k)^(e+1)+(j*k)^(e+1)+(i*j)^(e+1))
  have hm : 3*(K+4) ≤ 3*(K+4)*a := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3*(K+4)) (show 1 ≤ a by
      change 0 < a; unfold a; positivity)
  have hn : mapCost r (i*k) ((i*k)^e) + mapCost r (j*k) ((j*k)^e) +
      mapCost (i*j) r ((i*j)^e) ≤ 95*a := by
    apply (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans
    unfold a
    rw [Nat.pow_succ,Nat.pow_succ (j*k),Nat.pow_succ (i*j)]
    exact le_of_eq (by ring)
  calc
    _ = 8+(dc d e + ac d e) := by omega
    _ ≤ _ := Nat.add_le_add_left (ha d e) 8
    _ ≤ 188*(d+e+1) + r^d*(3*(K+4)*a+95*a) := by
      rw [← Nat.add_assoc 8]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 188*(d+e+1) + r^d*(3*(K+4)*a+95*a)*2 := by omega
    _ = _ := by unfold a; ring

private theorem levels (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hr : 2 ≤ r) (ha : Aligned i j k r K dc ac) (d n : ℕ) :
    downToll dc d n + downToll ac d n ≤
      2 + (3*(K+4)+95)*r^d*work i j k r n + 188*n*(d+n) := by
  induction n generalizing d with
  | zero => simp only [downToll,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]; omega
  | succ n ih =>
    rw [downToll,downToll,work]
    have hs := Nat.add_le_add (level hi hj hk hr ha d n) (ih (d+1))
    rw [Nat.pow_succ r d] at hs
    apply le_trans _ (le_trans hs _)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)

theorem pow_le_work (i j k r n : ℕ) : r^n ≤ work i j k r n := by
  induction n with
  | zero => simp [work]
  | succ n ih =>
    rw [Nat.pow_succ',work]
    exact (Nat.mul_le_mul_left r ih).trans (Nat.le_add_right _ _)

private theorem square (h : ℕ) : h*h ≤ 3*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    by_cases hh : 3 ≤ h
    · rw [Nat.pow_succ]
      nlinarith
    · rcases show h = 0 ∨ h = 1 ∨ h = 2 by omega with rfl | rfl | rfl <;> decide

/-- Total cost of the two sweeps, including the explicit leaf producer. -/
theorem total (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hr : 2 ≤ r) (ha : Aligned i j k r K dc ac) (h : ℕ) :
    2+downToll dc 0 h+Leaf.toll r h+upToll ac h 0 ≤
      (3*(K+4)+701)*work i j k r h := by
  have hs := levels hi hj hk hr ha 0 h
  simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add,Nat.mul_assoc 188] at hs
  have h₁ := pow_le_work i j k r h
  have h₂ := (Nat.pow_le_pow_left hr h).trans h₁
  have h₃ := square h
  have h₄ : h < 2^h := Nat.lt_two_pow_self
  rw [same_toll,Leaf.toll]
  rw [Nat.add_mul (3*(K+4)) 95] at hs
  rw [Nat.add_mul (3*(K+4)) 701]
  omega

theorem uniform {F : Type} [Field F] {m : ℕ} {s : ℝ}
    (kernel : UniformKernel F i j k r m s)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hr : 2 ≤ r) (ha : Aligned i j k r K dc ac) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ h : ℕ,
      u ≤ m^h ∧ m^h < m*u ∧
      ((2+downToll dc 0 h+Leaf.toll r h+upToll ac h 0 : ℕ):ℝ) ≤ D*(u:ℝ)^s := by
  obtain ⟨D,hd,hu⟩ := kernel.2
  let M := 3*(K+4)+701
  have hm : 0 < (M:ℝ) := by unfold M; positivity
  refine ⟨(M:ℝ)*D,by positivity,fun u h₀ => ?_⟩
  obtain ⟨h,h₁,h₂,h₃⟩ := hu u h₀
  refine ⟨h,h₁,h₂,?_⟩
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ hm.le)
  exact_mod_cast total hi hj hk hr ha h

/-- Exact number of records between one depth and the leaves.  Since the
returning sweep is in reverse order, this is also its prefix counter. -/
def records (n : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | d, e+1 => n d e + records n (d+1) e

def across (i j k r d e : ℕ) := r^d*(
  mapGateCount r (i*k) ((i*k)^e) + mapGateCount r (j*k) ((j*k)^e))

def back (i j r d e : ℕ) := r^d*mapGateCount (i*j) r ((i*j)^e)

theorem records_le (n : ℕ → ℕ → ℕ) (d e : ℕ) :
    records n d e ≤ records n 0 (d+e) := by
  induction d generalizing e with
  | zero => simp
  | succ d ih =>
    rw [show d+1+e = d+(e+1) by omega]
    exact Nat.le_trans (by rw [records]; omega) (ih (e+1))

private theorem map_count (rows : ℕ) {terms : ℕ} (ht : 0 < terms) (n : ℕ) :
    mapGateCount rows terms n ≤ 4*rows*terms*n := by
  have hx : n ≤ terms*n := by simpa using Nat.mul_le_mul_right n ht
  unfold mapGateCount
  apply le_trans (Nat.mul_le_mul_left rows (show terms*(n+n)+n ≤ 4*(terms*n) by
    rw [Nat.mul_add]; omega))
  exact le_of_eq (by ring)

theorem record_bound (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hr : 0 < r) (d e : ℕ) :
    records (across i j k r) d e + r^(d+e) + records (back i j r) d e ≤
      2*r^d*work i j k r e := by
  induction e generalizing d with
  | zero => simp only [records,work,Nat.add_zero,Nat.zero_add,Nat.mul_one]; omega
  | succ e ih =>
    have h₁ := map_count r (show 0 < i*k by positivity) ((i*k)^e)
    have h₂ := map_count r (show 0 < j*k by positivity) ((j*k)^e)
    have h₃ := map_count (i*j) hr ((i*j)^e)
    have hl : across i j k r d e + back i j r d e ≤
        2*r^d*(2*r*((i*k)^(e+1)+(j*k)^(e+1)+(i*j)^(e+1))) := by
      unfold across back
      rw [← Nat.mul_add]
      apply (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃)).trans
      rw [Nat.pow_succ (i*k),Nat.pow_succ (j*k),Nat.pow_succ (i*j)]
      exact le_of_eq (by ring)
    have hs := Nat.add_le_add hl (ih (d+1))
    rw [records,records,work,show d+(e+1) = d+1+e by omega]
    rw [Nat.pow_succ r d] at hs
    apply le_trans _ (le_trans hs _)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)

end WMI.Packed.Schedule

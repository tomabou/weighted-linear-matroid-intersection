import WMI.PackedDrive

/-!
# Space, tape and instruction charges for the row-major product

Both actual operands terminate before the literal bank. The allocated
output slab follows the last temporary wire. Its padded stride is j^h;
the full output allocation is bounded by the rank power. Emitted records
and logarithmic-depth coordinate arithmetic are counted separately.
-/
namespace WMI.Packed.Transfer
open WMI.Packed.Tape WMI.Packed.Arena WMI.TensorSeeds
variable {F : Type} {m bank q z r h i j k p l w X Y : ℕ}

theorem Room.plan (hx : X+p*l ≤ bank) (hy : Y+l*w ≤ bank)
    (hz : z < bank+q) (hm : wires bank q r h + r^h ≤ m)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (hp : p ≤ i^h) (hl : l ≤ k^h) (hw : w ≤ j^h) :
    Room m bank q (first bank q) (second bank q r h) (output bank q r h)
      (temp bank q r h) z r h i j k p l w X Y (wires bank q r h) := by
  have h₀ := Nat.pow_le_pow_left hi h
  have h₁ := Nat.pow_le_pow_left hj h
  have h₂ := Nat.pow_le_pow_left hk h
  have hs := allocated (r:=r) (h:=h) hz (m:=m) (by omega)
  refine ⟨hs,?_,?_,?_,?_,?_⟩
  all_goals
    unfold wires temp output second first span at *
    rw [Nat.succ_mul h] at *
  · refine ⟨hp,hl,?_,?_,?_,Or.inl ?_,Or.inl ?_⟩
    all_goals first | omega | simp only [Permute.extent,Permute.total,ite_true,← Nat.mul_pow]; omega
  · refine ⟨hl,hw,?_,?_,?_,Or.inl ?_,Or.inl ?_⟩
    all_goals first | omega | simp only [Permute.extent,Permute.total,ite_true,← Nat.mul_pow]; omega
  · refine ⟨Nat.zero_le _,Nat.zero_le _,?_,?_,?_,Or.inl ?_,Or.inl ?_⟩
    all_goals first | omega | simp only [Permute.extent,Permute.total,reduceCtorEq,ite_false,← Nat.mul_pow]; omega
  · omega
  · omega

theorem records_le (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r) (h : ℕ) :
    records i j k r h ≤ 5 * work i j k r h := by
  have hw := Schedule.pow_le_work i j k r h
  have hL := Nat.pow_le_pow_left hi h
  have hR := Nat.pow_le_pow_left hj h
  have hO := Nat.pow_le_pow_left hk h
  have hh := Schedule.record_bound h₁ h₂ h₃ (by omega : 0 < r) 0 h
  simp only [Nat.zero_add,Nat.pow_zero,Nat.mul_one] at hh
  simp only [records,Producer.budget,Permute.total,← Nat.mul_pow]
  omega

private theorem perm_le {a c : ℕ} (ha : a*c ≤ r) (hc : 0 < c) (hr : 0 < r) (h : ℕ) :
    Permute.charge a c h ≤ (97+6*(a+c))*((h+1)^2*r^h) := by
  let t := (h+1)^2
  have h₁ : 1 ≤ t := Nat.one_le_pow _ _ (by omega)
  have h₂ : h ≤ t := by unfold t; nlinarith
  have h₃ : h*h ≤ t := by unfold t; nlinarith
  have h₄ : 1 ≤ r^h := Nat.one_le_pow _ _ hr
  have h₅ := Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right a hc).trans ha) h
  have h₆ : a^h*c^h ≤ r^h := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left ha _
  have h₇ : t ≤ t*r^h := by simpa using Nat.mul_le_mul_left t h₄
  have h₈ : r^h ≤ t*r^h := by simpa using Nat.mul_le_mul_right (r^h) h₁
  have hg : 3 + Permute.cost a c h ≤ (70+6*(a+c))*t := by
    have hb := Nat.mul_le_mul_left (6*(a+c)) h₂
    unfold Permute.cost Morton.charge
    rw [Nat.add_mul 28,Nat.mul_assoc 4 h,Nat.add_mul 70]
    omega
  have hm := Nat.mul_le_mul h₆ hg
  unfold Permute.charge Grid.bound
  rw [Nat.mul_add (a^h),← Nat.mul_assoc (a^h) (c^h),Nat.mul_comm (a^h) 5]
  rw [show (97+6*(a+c))*((h+1)^2*r^h) = 27*(t*r^h) + r^h*((70+6*(a+c))*t)
    by unfold t; ring]
  omega

theorem charge_le (c : Codec F) (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r) (h : ℕ) :
    charge c i j k r h ≤ (900+12*(i+j+k)+5*(13+Tape.cost c))*
      (work i j k r h+(h+1)^2*r^h) := by
  have hr : 0 < r := by omega
  have hL := perm_le hi h₃ hr h
  have hR := perm_le hj h₂ hr h
  have hO := perm_le hk h₂ hr h
  have hp : permCost i j k h ≤ (291+12*(i+j+k))*((h+1)^2*r^h) := by
    apply (Nat.add_le_add (Nat.add_le_add hL hR) hO).trans
    exact le_of_eq (by ring)
  have hw := Schedule.pow_le_work i j k r h
  have hw' : 1 ≤ r^h := Nat.one_le_pow _ _ hr
  have hc := Nat.mul_le_mul_right (13+Tape.cost c) (records_le hi hj hk h₁ h₂ h₃ h₄ h)
  have hcost : charge c i j k r h ≤
      (768+5*(13+Tape.cost c))*work i j k r h + (291+12*(i+j+k))*((h+1)^2*r^h) := by
    unfold charge
    rw [Nat.add_mul 768]
    rw [show 5*work i j k r h*(13+Tape.cost c) = 5*(13+Tape.cost c)*work i j k r h by ring] at hc
    omega
  apply hcost.trans
  rw [Nat.mul_add (900+12*(i+j+k)+5*(13+Tape.cost c))]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

end WMI.Packed.Transfer

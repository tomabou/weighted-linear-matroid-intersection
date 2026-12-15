import WMI.CostRadixRAM

/-!
# Stable addresses for counting radix

The address of occurrence j is number of all earlier buckets plus the
number of preceding occurrences of the same bucket in the current
input. In particular equal keys cannot change relative order.
-/
namespace WMI.Cost.Radix
open Finset
noncomputable section

def hits (digit : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, k => hits digit j k + if digit j=k then 1 else 0

def before (digit : ℕ → ℕ) (n k : ℕ) := ∑ h ∈ range k, hits digit n h

def place (digit : ℕ → ℕ) (n j : ℕ) := before digit n (digit j)+hits digit j (digit j)

variable {f : ℕ → ℕ} {n j k : ℕ}

theorem hits_mono (k : ℕ) : Monotone (fun j => hits f j k) :=
  monotone_nat_of_le_succ (fun _ => Nat.le_add_right _ _)

theorem hits_count : hits f j k ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [hits]; split <;> omega

theorem before_mono (n : ℕ) : Monotone (before f n) := by
  intro j k h
  unfold before
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)

theorem before_succ : before f n (k+1) = before f n k + hits f n k := by
  unfold before
  exact sum_range_succ _ _

theorem before_bound : before f n k ≤ n := by
  induction n with
  | zero => simp [before,hits]
  | succ n ih =>
    simp only [before,hits,sum_add_distrib] at *
    rw [sum_ite_eq]
    split <;> omega

theorem place_lt (hj : j<n) : place f n j < n := by
  have h₁ := before_bound (f:=f) (n:=n) (k:=f j+1)
  rw [before_succ] at h₁
  have hh : hits f (j+1) (f j) ≤ hits f n (f j) := (hits_mono _) (by omega)
  rw [hits,ite_eq_left rfl] at hh
  unfold place
  omega

theorem scatter_ptr (h : j≤n) : before f n k+hits f j k ≤ n := by
  have h₁ := before_bound (f:=f) (n:=n) (k:=k+1)
  rw [before_succ] at h₁
  exact (Nat.add_le_add_left ((hits_mono _) h) _).trans h₁

theorem place_order {u v : ℕ} (hu : u<n) (h : f u < f v) :
    place f n u < place f n v := by
  have h₁ : before f n (f u+1) ≤ before f n (f v) := (before_mono _) (by omega)
  rw [before_succ] at h₁
  have hh : hits f (u+1) (f u) ≤ hits f n (f u) := (hits_mono _) (by omega)
  rw [hits,ite_eq_left rfl] at hh
  unfold place
  omega

theorem place_stable {u v : ℕ} (hu : u<v) (h : f u=f v) : place f n u < place f n v := by
  have hh : hits f (u+1) (f u) ≤ hits f v (f u) := (hits_mono _) (by omega)
  rw [hits,ite_eq_left rfl] at hh
  unfold place
  rw [←h]
  omega

theorem place_injective : Function.Injective (fun j : Fin n => (⟨place f n j.val,place_lt j.isLt⟩ : Fin n)) := by
  intro i j h
  have hv : place f n i.val = place f n j.val := congrArg Fin.val h
  by_contra ne
  rcases lt_trichotomy (f i.val) (f j.val) with hl|he|hr
  · have hh := place_order i.isLt hl; omega
  · rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => ne (Fin.ext h)) with h'|h'
    · have hh := place_stable (n:=n) h' he; omega
    · have hh := place_stable (n:=n) h' he.symm; omega
  · have hh := place_order j.isLt hr; omega

def perm (f : ℕ → ℕ) (n : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (place_injective (f:=f)))

@[simp] theorem perm_apply (j : Fin n) : (perm f n j).val = place f n j.val := rfl

end
end WMI.Cost.Radix


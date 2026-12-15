import WMI.PackedKernel
import WMI.TensorPadding
import Mathlib.Data.Nat.Sqrt

/-!
# Packed kernels for arbitrary (not necessarily power-sized) rectangles

These statements keep the actual gate budget and the loaded RAM conclusion.
The witnesses depend only on the dimensions, not on the matrix entries. The
charged preparation of these witnesses from a cold input is not asserted.
-/

namespace WMI.Packed.Kernel

variable {F : Type} [Field F] [Fintype F] {p k w p' k' w' budget : ℕ}

theorem Sized.shrink (h : Sized F p' k' w' budget)
    (hp : p ≤ p') (hk : k ≤ k') (hw : w ≤ w') :
    Sized F p k w budget := by
  obtain ⟨m,C,hm,hc,hg,_⟩ := h
  obtain ⟨D,hd,heq⟩ := hc.shrink hp hk hw
  rw [← heq] at hg
  exact ⟨m,D,hm,hd,hg,onRAM hd hg⟩

def Thin (F : Type) [Field F] [Fintype F] (s : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ budget : ℕ,
    (budget : ℝ) ≤ D * (u:ℝ)^s ∧
    ∀ p k w : ℕ, p ≤ u → k ≤ Nat.sqrt (u-1) + 1 → w ≤ u → Sized F p k w budget

def Wide (F : Type) [Field F] [Fintype F] (C : ℕ) (s : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ budget : ℕ,
    (budget : ℝ) ≤ D * (u:ℝ)^s ∧
    ∀ p k w : ℕ, p ≤ u → k ≤ u → w ≤ u^C → Sized F p k w budget

theorem Family.thin {m : ℕ} {s : ℝ} (h : Family F (m^2) (m^2) m (m^2) s) :
    Thin F s := by
  obtain ⟨D,hd,hf⟩ := h
  refine ⟨D,hd,fun u hu => ?_⟩
  obtain ⟨n,z,hlo,_,hz,hs⟩ := hf u hu
  refine ⟨z,hz,fun p k w hp hk hw =>
    hs.shrink (hp.trans hlo) (hk.trans ?_) (hw.trans hlo)⟩
  apply Nat.sqrt_lt'.mpr
  rw [← pow_mul, Nat.mul_comm n, pow_mul]
  omega

theorem Family.wide {m C : ℕ} {s : ℝ} (h : Family F m (m^C) m m s) :
    Wide F C s := by
  obtain ⟨D,hd,hf⟩ := h
  refine ⟨D,hd,fun u hu => ?_⟩
  obtain ⟨n,z,hlo,_,hz,hs⟩ := hf u hu
  refine ⟨z,hz,fun p k w hp hk hw =>
    hs.shrink (hp.trans hlo) (hk.trans hlo) (hw.trans ?_)⟩
  rw [← pow_mul, Nat.mul_comm C, pow_mul]
  exact Nat.pow_le_pow_left hlo C

/-- Both exact rectangle shapes from §5.1 at all positive outer sizes,
including their partial boundary tiles. -/
theorem arbitrary (F : Type) [Field F] [Fintype F] {η : ℝ} (hη : 0 < η) :
    Thin F (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 ∧ Wide F C (1+(C:ℝ)+η/2) := by
  obtain ⟨C,hc,hg,h⟩ := accelerated F hη
  obtain ⟨⟨_,_,_,hm⟩,⟨_,_,_,hn⟩⟩ := h 1
  exact ⟨hm.thin,C,hc,hg,hn.wide⟩

end WMI.Packed.Kernel

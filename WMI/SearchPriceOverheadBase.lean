import WMI.PackedTileLaneRate
import WMI.FrozenSearch

namespace WMI.Search.Build.CrossingBill
open WMI.Packed WMI.Packed.Tile WMI.Search Finset
noncomputable section

def leftArea (a k w : ℕ) : ℝ :=
  1+a+k+w+(a:ℝ)*k+(a:ℝ)*w+(k:ℝ)*w

def basic (a w : ℕ) : ℝ := 1+a+w+(a:ℝ)*w

def rightArea (a k y H : ℕ) : ℝ :=
  ((a:ℝ)*y/(2:ℝ)^H+a+y+(2:ℝ)^H+
    ((a:ℝ)*k/(2:ℝ)^H+a+k+(2:ℝ)^H))*(H+1)+(y:ℝ)*k

def norm (r n h L : ℕ) : ℝ := (n:ℝ)*Real.sqrt r*Real.sqrt h/L

structure Geometry (r n h L k : ℕ) : Prop where
  rank : 0<r
  length : r≤n
  cut : 0<h
  cutoff : h≤r
  lanes : 0<L
  laneBound : (L:ℝ)≤4*Real.sqrt r
  inner : (k:ℝ)≤2*Real.sqrt r
  aspect : L=1 ∨ r*r≤n

theorem Geometry.sqrtOne (R : Geometry r n h L k) : 1≤Real.sqrt h :=
  Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.one_le_of_lt R.cut))

theorem Geometry.minor (R : Geometry r n h L k) : (r:ℝ)≤4*((n:ℝ)/L) := by
  have pos : 0<(L:ℝ) := by exact_mod_cast R.lanes
  have nr : (r:ℝ)≤n := by exact_mod_cast R.length
  rw [show 4*((n:ℝ)/L)=4*n/L by ring]
  apply (le_div_iff₀ pos).mpr
  rcases R.aspect with l|wide
  · simp [l]
    linarith
  · have re : (1:ℝ)≤r := by exact_mod_cast Nat.one_le_of_lt R.rank
    have rr : Real.sqrt r≤r := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) r),Real.one_le_sqrt.mpr re]
    have Q : (r:ℝ)*r≤n := by exact_mod_cast wide
    have T := mul_le_mul_of_nonneg_left (R.laneBound.trans (mul_le_mul_of_nonneg_left rr (by norm_num))) (Nat.cast_nonneg (α:=ℝ) r)
    nlinarith only [T,mul_le_mul_of_nonneg_left Q (by norm_num : (0:ℝ)≤4)]

end
end WMI.Search.Build.CrossingBill

import WMI.CostRadixSetup
import WMI.SearchDynamicQueue

/-! All cap-local tape offsets use original word width even when the
active problem is much smaller. The radix preflight needs only a fixed
multiple of the logarithm of the physical dimension. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Contract WMI.Cost WMI.PivotCache.Seed

theorem radix_width {C N b : ℕ} (CN : C≤N) (h : wordBits 16 N≤b) :
    8*Radix.baseBits (2*C)≤b := by
  let L := logUnit N
  have B : N+2<2^L := Nat.lt_log2_self
  have A : 2*C<2^(L+1) := by
    rw [pow_succ, Nat.mul_comm]
    omega
  have Lp : 0<L := by unfold L logUnit;omega
  have W : Radix.baseBits (2*C)≤L+1 := by
    by_cases e : C=0
    · subst C
      simp [Radix.baseBits]
    · have q := (Nat.log2_lt (by omega : 2*C≠0)).mpr A
      unfold Radix.baseBits
      omega
  change 16*L≤b at h
  omega

theorem native_radix {r n b g y : ℕ}
    (h : wordBits (degree g y+2) (Window b r n)≤b) :
    Radix.baseBits (2*cols r n)*8≤b := by
  have K : 16≤degree g y+2 := by unfold degree;have := le_max_left (g+21) (y+2);omega
  have M := Nat.mul_le_mul_right (logUnit (Window b r n)) K
  have width : wordBits 16 (Window b r n)≤b := M.trans h
  rw [Nat.mul_comm]
  exact radix_width (Nat.le_add_right _ _) width

end WMI.Search.Build.Rebase.DynamicLayout

import WMI.PivotPackedMove

/-! # A pivot fits both the scalar and packed clock envelopes -/
namespace WMI.PivotCache.PackedMove
open WMI.RAM WMI.Packed

def factor (q : ℕ) := 200+43*q+24*q*q

/-- A cheap conversion from packet count to the number of original
columns: the only overhead is one partially occupied packet. -/
theorem packetHorizon (n L : ℕ) : Rows.parts n L*L ≤ n+L := by
  unfold Rows.parts
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem lane_bound {q r n L k enter : ℕ} (hr : 0<r) (hL : 0<L)
    (he : enter<n) (hfit : r*L≤n) :
    (ticks q r k n L enter+1)*L ≤ 3*factor q*n*(k+1) := by
  have hp := packetHorizon n L
  have hv : L≤n := (Nat.le_mul_of_pos_left _ hr).trans hfit
  have hg : r*L+Rows.parts n L*L≤3*n := by omega
  have hc := PackedCommit.charged q k r n L enter hL he hr
  unfold ticks PackedPrep.ticks URefine.ticks
  have hterm :
      4+(11+(PlaneVAppend.cost q k (Rows.parts n L)+(6+5*(enter/L))))+
        (2+(UCall.ticks q r k+2)+2)+1 =
      4+(11+(PlaneVAppend.cost q k (Rows.parts n L)+(6+5*(enter/L))))+
        (4+UCall.ticks q r k)+2+1 := by omega
  rw [hterm]
  refine (Nat.mul_le_mul_right L hc).trans ?_
  change (factor q*(r+Rows.parts n L)*(k+1))*L ≤ _
  have eq :
      (factor q*(r+Rows.parts n L)*(k+1))*L =
        factor q*(k+1)*(r*L+Rows.parts n L*L) := by ring
  rw [eq]
  refine (Nat.mul_le_mul_left (factor q*(k+1)) hg).trans ?_
  exact le_of_eq (by ring)

theorem sqrt_charge {q r n L k enter : ℕ} (hr : 0<r) (hL : 0<L)
    (he : enter<n) (hfit : r*L≤n) (hk : k<Cost.blockSize r) :
    ((ticks q r k n L enter+1:ℕ):ℝ) ≤
      6*(factor q:ℝ)*n*Real.sqrt r/L := by
  have hc : ((ticks q r k n L enter+1:ℕ):ℝ)*L ≤
      3*(factor q:ℝ)*n*((k:ℝ)+1) := by exact_mod_cast lane_bound (q:=q) (k:=k) hr hL he hfit
  have hcap : (k:ℝ)+1 ≤ Cost.blockSize r := by exact_mod_cast hk
  have hk' := hcap.trans (Cost.blockSize_bounds hr).2
  refine (le_div_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)).mpr (hc.trans ?_)
  calc
    _ ≤ 3*(factor q:ℝ)*n*(2*Real.sqrt r) :=
      mul_le_mul_of_nonneg_left hk' (by positivity)
    _ = _ := by ring

end WMI.PivotCache.PackedMove


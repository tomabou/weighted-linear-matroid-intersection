import WMI.PivotPanelHeader
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Charging repeated gathering across the packed flush

Rounding the number of column packets up once more to rank-wide panels
does not reintroduce an unpacked column term. The left operand is recopied
once per panel; its cumulative cost is O_F(k*(packets+r)).
The bound is for the gather and panel dispatch overhead only.
-/
namespace WMI.PivotCache.GatherCost
open WMI.Packed WMI.PivotCache

def gatherBill (q r k packets width : Nat) :=
  Rows.parts packets width * (20+GatherReady.ticks q r k width)

theorem panel_round (r packets : Nat) :
    Rows.parts packets r * r ≤ packets+r := by
  unfold Rows.parts
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem per_panel (q r k : Nat) (hr : 0 < r) (hk : 0 < k) :
    20+GatherReady.ticks q r k r ≤ (66+14*q)*r*k := by
  have h1 : 1 ≤ r*k := by exact Nat.mul_pos hr hk
  have h2 : r ≤ r*k := by simpa using Nat.mul_le_mul_left r hk
  have h3 : k ≤ r*k := by simpa using Nat.mul_le_mul_right k hr
  have hs : GatherReady.ticks q r k r = 28+9*(r+k)+(14*q)*r*k := by
    unfold GatherReady.ticks
    ring
  have hh : 20+(28+9*(r+k)+(14*q)*r*k) ≤ 66*(r*k)+(14*q)*r*k := by omega
  rw [hs]
  apply hh.trans
  exact le_of_eq (by ring)

theorem full (q r k packets : Nat) (hr : 0 < r) (hk : 0 < k) :
    gatherBill q r k packets r ≤ (66+14*q)*k*(packets+r) := by
  unfold gatherBill
  apply (Nat.mul_le_mul_left (Rows.parts packets r) (per_panel q r k hr hk)).trans
  rw [show Rows.parts packets r*((66+14*q)*r*k) = (66+14*q)*k*(Rows.parts packets r*r) by ring]
  exact Nat.mul_le_mul_left _ (panel_round r packets)

theorem lane_cancellation (q r k n lanes : Nat) (hr : 0 < r) (hk : 0 < k)
    (hL : 0 < lanes) :
    gatherBill q r k (Rows.parts n lanes) r ≤ (66+14*q)*k*(n/lanes+r+1) := by
  apply (full q r k _ hr hk).trans
  apply Nat.mul_le_mul_left
  have h : Rows.parts n lanes ≤ n/lanes+1 := by
    unfold Rows.parts
    apply (Nat.div_le_div_right (show n+lanes-1 ≤ n+lanes by omega)).trans
    exact (Nat.add_div_right n hL).le
  omega

end WMI.PivotCache.GatherCost

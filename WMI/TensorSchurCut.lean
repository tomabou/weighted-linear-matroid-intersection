import WMI.TensorSchurTile
import WMI.CostProfileGroupBoot

/-! Arithmetic justification of the packed Schur tile's active-lane
geometry. The native group cursor supplies the actual width and tail
count; no per-group liveness certificate is an input to the program. -/
namespace WMI.TensorPrune.SchurCut
open WMI.RAM WMI.Packed WMI.Cost.ProfileDriver
variable {g : Layout} {b off rem cap : ℕ} {s : State b}

/-- Restrict full-stream liveness to the current contiguous group. A
non-final group is all live; the final group's last packet is the only
packet whose out-of-input lanes must be zeroed. -/
theorem arithmetic (hP : g.packets=Rows.parts g.columns g.lanes)
    (hN : 0<g.columns) (hL : 0<g.lanes) (hCover : off+rem=g.packets)
    (hRem : 0<rem) (hCap : 0<cap) :
    SchurTile.Cut g off (min rem cap)
      (if rem≤cap then Groups.lastLanes g else g.lanes) g.lanes := by
  obtain ⟨_,_,_,_,hLast⟩ := Groups.count_nonempty g hP hN hL
  have hWidth : 0<min rem cap := Nat.lt_min.2 ⟨hRem,hCap⟩
  have within : off+min rem cap≤g.packets := by
    have := min_le_left rem cap
    omega
  refine ⟨hWidth,rfl,within,?_,?_⟩
  · split
    · exact hLast
    · exact le_rfl
  · intro j hj l hl
    have hi : off+j<g.packets := by omega
    rw [Groups.final_activity g hP hN hL hi hl]
    by_cases h : rem≤cap
    · rw [min_eq_left h,ite_eq_left h]
      have eq : off+j+1<g.packets ↔ j+1<rem := by omega
      rw [eq]
    · have hp : off+j+1<g.packets := by
        have := min_le_right rem cap
        omega
      simp [ite_eq_right h,hp,hl]

/-- Mathematical geometry accompanies the exact live register contract
from the real group-choice code. -/
theorem from_setup (A : Groups.Setup s off rem cap g.packets (Groups.lastLanes g) g.lanes)
    (hP : g.packets=Rows.parts g.columns g.lanes)
    (hN : 0<g.columns) (hL : 0<g.lanes) (hCover : off+rem=g.packets)
    (hRem : 0<rem) (hCap : 0<cap) :
    Tile.Group s off (min rem cap) (if rem≤cap then Groups.lastLanes g else g.lanes) ∧
      SchurTile.Cut g off (min rem cap)
        (if rem≤cap then Groups.lastLanes g else g.lanes) g.lanes :=
  ⟨A.group,arithmetic hP hN hL hCover hRem hCap⟩

/-- Fully executable bridge from an ordinary group cursor, charging the
same native `choose` block that the encompassing controller calls. -/
theorem from_cursor (A : Groups.Cursor s off rem cap g.packets (Groups.lastLanes g) g.lanes)
    (hP : g.packets=Rows.parts g.columns g.lanes)
    (hN : 0<g.columns) (hL : 0<g.lanes) (hCover : off+rem=g.packets)
    (hRem : 0<rem) (hCap : 0<cap) (hc : cap<2^b) (hr : rem<2^b) (hw : 1<2^b) :
    ∃ t cost, Exec Groups.choose s cost t ∧ cost≤8 ∧ Groups.chosen s t ∧
      Groups.Setup t off rem cap g.packets (Groups.lastLanes g) g.lanes ∧
      SchurTile.Cut g off (min rem cap)
        (if rem≤cap then Groups.lastLanes g else g.lanes) g.lanes := by
  obtain ⟨t,j,hj,hCost,hSetup,hFrame⟩ := Groups.choose_exec A hc hr hw
  exact ⟨t,j,hj,hCost,hFrame,hSetup,(from_setup hSetup hP hN hL hCover hRem hCap).2⟩

end WMI.TensorPrune.SchurCut

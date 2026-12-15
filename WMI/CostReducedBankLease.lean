import WMI.CostReducedGeometry
import WMI.PivotTwinStart

/-! With the cutoff exponent selected after the fixed solver, all
compact event and dictionary arenas fit strictly below the genuine high
profile. No relocation or extra O(n) scan is needed. -/
namespace WMI.Cost.WideOuter.Reduced.Geometry
open WMI.RAM WMI.Contract WMI.Packed WMI.Cold WMI.Cost.WideFull
open WMI.PivotCache WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.GX.Net.Priority WMI.Search.Emit

variable {F : Type} [Field F] {q r k N b h g j qB P : ℕ} {e : F ≃ Fin q} {η : ℝ}

theorem reducedPower (hr : 2≤r) (hk : k≤r^2) (wide : Mode N r qB)
    (orig : originalEnd r N≤P) (degree : j≤qB+4) : ptr j k<P := by
  have cmp := (Nat.pow_le_pow_left (show k+2≤compactBase r k by unfold compactBase;omega) j).trans
    (compactPower hr hk degree)
  exact cmp.trans_lt (wide.1.trans_le (by rw [original_closed] at orig;nlinarith))

theorem reducedEngines (E : Engines e η g h) (hr : 2≤r) (rk : r≤k)
    (hk : k≤r^2) (wide : Mode N r qB) (orig : originalEnd r N≤P) (word : P<2^b)
    (degree : E.tier j+1≤qB+4) :
    E.stop r k+(k+2)^j < P ∧
      queue (ptr (E.tier j) k) r (k+r) + Stage.eventMax r (k+r) < P ∧
      ptr (E.tier j+1) k < 2^b := by
  have Z := E.space (by omega) rk
  have top := reducedPower (j:=E.tier j+1) hr hk wide orig degree
  refine ⟨(E.span j Z).trans_lt ?_,(E.top j Z).trans_lt top,top.trans word⟩
  exact reducedPower hr hk wide orig (by omega)

end WMI.Cost.WideOuter.Reduced.Geometry

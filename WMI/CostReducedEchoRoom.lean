import WMI.CostReducedEchoReady
import WMI.CostReducedRoomActual

/-! The whole compact physical arena, from rows through the signed
rank/recode area, fits the single original-input word width. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.PivotCache WMI.PivotCache.Bank WMI.PivotCache.TwinDual
open WMI.PivotCache.Rebase.Register WMI.Cost.WideFull
variable {F : Type} [Field F] {q b r n k g h qB y C : ℕ} {e : F ≃ Fin q} {η : ℝ}
variable {B : Twin.Engines e η g h}

theorem echo_room_wide (rank : 2≤r) (rk : r≤k) (hk : k≤r^2)
    (wide : Mode n r qB) (wb : b=wordBits C n)
    (coef : ∀ x, B.cw x≤C) (one : 1≤C) (ky : 3≤y)
    (deg₀ : B.reserve+3≤qB+4) (deg₁ : B.tier (q+25)≤qB+4)
    (deg₂ : SortedStep.slot B+3≤qB+4) :
    EchoRoom B r k b (B.tier y) := by
  have hr : 0<r := by omega
  have hs : 0<k := hr.trans_le rk
  have W : logUnit n≤b := by
    rw [wb]
    exact Nat.le_mul_of_pos_left (logUnit n) (by omega)
  have kn : k≤n :=
    ((hk.trans (Nat.pow_le_pow_right hr (show 2≤3*(qB+4) by omega))).trans_lt wide.1).le
  have cap : B.Fits k b := fun x=>wb.symm ▸ wordBits_reduce kn (coef x)
  have G := B.region y (B.space hr rk)
  have pow : (k+2)^3≤(k+2)^y := Nat.pow_le_pow_right (by omega) ky
  have w : 4+(k+r+r)≤(k+2)^3 := by nlinarith [Nat.zero_le (k^3)]
  exact ⟨cap,by omega,stage_counter rank hk wide deg₀ W rk,
    stage_power rank hk wide deg₁ W,stage_power rank hk wide deg₂ W⟩

end WMI.Cost.WideOuter.Reduced.Lifecycle


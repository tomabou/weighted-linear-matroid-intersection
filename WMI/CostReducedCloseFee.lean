import WMI.CostReducedBootCycle
import WMI.GXCompactReload

/-! Explicit relation between the standalone terminal flush and the
actual miss route, which contains that flush, a signed repair, and
fresh-register installation. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.PivotCache WMI.PivotCache.TwinDual
open WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
noncomputable section
variable {F : Type} [Field F] {q g h r k y j b : ℕ} {e : F ≃ Fin q} {η A : ℝ}
variable {B : Twin.Engines e η g h}

theorem close_le_reload (h : 0≤A) :
    boundaryFee B r k 0 8+(B.reserve+11:ℕ)≤Generic.reload B r k b y j A := by
  have c : B.reserve+11≤Register.cost B.reserve y j .miss := by
    unfold Register.cost
    omega
  have C : (B.reserve:ℝ)+11≤Register.cost B.reserve y j .miss := by exact_mod_cast c
  unfold Generic.reload
  push_cast
  linarith only [C,h,
    show 0≤(Generic.fixed q (e 0).val B.reserve:ℝ)*(logUnit r+b)*(k*r) by positivity,
    Nat.cast_nonneg (α:=ℝ) (ResetMask.length r (k+r))]

theorem absolute_setup (B : Twin.Engines e η g h) (r k y j : ℕ) :
    (bootCompactTicks B r k y j:ℝ)+(A+((cost B.reserve y j .boot+ResetMask.length r (k+r):ℕ):ℝ)) =
      ((B.reserve+11+2*(cost B.reserve y j .boot+ResetMask.length r (k+r)):ℕ):ℝ)+A := by
  unfold bootCompactTicks
  push_cast
  ring

end
end WMI.Cost.WideOuter.Reduced.Lifecycle


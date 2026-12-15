import WMI.CostReducedEchoFees
import WMI.CostReducedUnitFee
import WMI.CostReducedFees

/-! Full compact tariff validation, modulo the per-trial search producer.
Any fixed polynomial search coefficient can be combined with the true
native pivot, reprice, reset, mirror, sorting and finalization fees. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
noncomputable section
variable {F : Type} [Field F] {q b r k g h y j p jR : ℕ} {e : F ≃ Fin q} {η ρ K M : ℝ}
variable {B : Twin.Engines e η g h}

noncomputable def selectC (B : Twin.Engines e η g h) (y j : ℕ) (M : ℝ) :=
  M+cheap B y j+unitC B+fullC B+restartC B y j+startC B y j

noncomputable def selectTower (r k b jR p : ℕ) : ℝ :=
  (w r k:ℝ)^jR*((b+1:ℕ):ℝ)^p

theorem echo_rates_coarse (hr : 0<r) (rk : r≤k) (hη : η≤1) (width : logUnit r≤b)
    (hj : 3≤jR) (hp : 1≤p) (K₀ : 0≤K) (M₀ : 0≤M)
    (search : K≤M*selectTower r k b jR p) :
    EchoRates B r k b y j ρ K (selectC B y j M*selectTower r k b jR p)
      (102*L r*(selectC B y j M*selectTower r k b jR p)) := by
  let T := selectTower r k b jR p
  let C := selectC B y j M
  have W : (1:ℝ)≤(w r k) := by exact_mod_cast (show 1≤w r k by unfold w;omega)
  have N : (1:ℝ)≤(b+1:ℕ) := by exact_mod_cast (Nat.le_add_left 1 b)
  have T₁ : 1≤T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ W) (one_le_pow₀ N)
  have T₃ : (w r k:ℝ)^3*(b+1:ℕ)≤T := by
    unfold T selectTower
    exact mul_le_mul (pow_le_pow_right₀ W hj)
      (by convert (pow_le_pow_right₀ N hp) using 1;rw [pow_one]) (by positivity) (by positivity)
  have C₃ : (w r k:ℝ)^3≤T := (le_mul_of_one_le_right (by positivity) N).trans T₃
  have C₂ : (w r k:ℝ)^2≤T := (pow_le_pow_right₀ W (by decide)).trans C₃
  have C₁ : (w r k:ℝ)≤T := by
    rw [←pow_one (w r k:ℝ)]
    exact (pow_le_pow_right₀ W (by decide)).trans C₂
  have D₀ := B.pos false
  have D₁ := B.pos true
  have RC : 0≤restartC B y j := by unfold restartC fullC;positivity
  have FC : 0≤fullC B := by unfold fullC;positivity
  have AC : 0≤startC B y j := by unfold startC;positivity
  have C₀ : 0≤C := by unfold C selectC;positivity
  have T₀ : 0≤T := (by norm_num : (0:ℝ)≤1).trans T₁
  have nonneg : 0≤C*T := mul_nonneg C₀ T₀
  have GA : (cheap B y j:ℝ)≤C := by unfold C selectC;linarith [Nat.cast_nonneg (α:=ℝ) (cheap B y j), Nat.cast_nonneg (α:=ℝ) (unitC B)]
  have UA : (unitC B:ℝ)≤C := by unfold C selectC;linarith [Nat.cast_nonneg (α:=ℝ) (cheap B y j), Nat.cast_nonneg (α:=ℝ) (unitC B)]
  have VA : fullC B≤C := by unfold C selectC;linarith [Nat.cast_nonneg (α:=ℝ) (cheap B y j), Nat.cast_nonneg (α:=ℝ) (unitC B)]
  have RA : restartC B y j≤C := by unfold C selectC;linarith [Nat.cast_nonneg (α:=ℝ) (cheap B y j), Nat.cast_nonneg (α:=ℝ) (unitC B)]
  have SA : startC B y j≤C := by unfold C selectC;linarith [Nat.cast_nonneg (α:=ℝ) (cheap B y j), Nat.cast_nonneg (α:=ℝ) (unitC B)]
  have MA : M≤C := by unfold C selectC;linarith [Nat.cast_nonneg (α:=ℝ) (cheap B y j), Nat.cast_nonneg (α:=ℝ) (unitC B)]
  have g := mul_le_mul GA C₁ (by positivity) C₀
  have u := mul_le_mul UA C₂ (by positivity) C₀
  have v := mul_le_mul VA C₃ (by positivity) C₀
  have rr := mul_le_mul RA T₃ (by positivity) C₀
  have a := mul_le_mul SA C₂ (by positivity) C₀
  have hh := search.trans (mul_le_mul_of_nonneg_right MA T₀)
  have Γ₀ : 0≤Resident.admin B r k y j := by unfold Resident.admin;positivity
  have U₀ : 0≤echoUnit B r k := by unfold echoUnit Resident.unitFee;positivity
  have V₀ : 0≤echoFlush B r k := by
    have p := dues_nn B r k 0 false
    have q := dues_nn B r k 0 true
    unfold echoFlush Resident.fullFee
    positivity
  have S₀ := echo_start_le B r k y j
  have S := S₀.trans a
  have R₀ : 0≤echoReload B r k b y j := by
    have G := dues_nn B r k 0 false
    have H := dues_nn B r k 0 true
    have b₀ : 0≤boundaryFee B r k 0 8 := by
      unfold boundaryFee forceFee
      exact add_nonneg (add_nonneg (Nat.cast_nonneg _) G) (add_nonneg (Nat.cast_nonneg _) H)
    unfold echoReload Generic.reload
    exact add_nonneg (add_nonneg b₀ (Nat.cast_nonneg _))
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  obtain ⟨rates,start⟩ := compact_rates hr (show 0<k+r by omega) nonneg Γ₀ U₀ R₀
    ((admin B y j r k).trans g) hh ((unit_le B hr rk).trans u) ((flush_le B hr hη).trans v)
    ((show echoReload B r k b y j≤restartC B y j*((w r k:ℝ)^3*(b+1:ℕ)) from
        by simpa only [mul_assoc] using echo_restart_le B hr rk hη width).trans rr) S
  exact ⟨rates,K₀,V₀,close_le_reload (by positivity),start,le_rfl⟩

end
end WMI.Cost.WideOuter.Reduced.Lifecycle


import WMI.CostReducedCycle

/-! The tiny retained dictionary need not satisfy the faster full-width
local rates. A uniform polynomial factor can dominate all compact
clock families, and is charged separately by WideFull.bill_poly. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.PivotCache.Rebase.Register WMI.PivotCache.ScaleLoop
noncomputable section

variable {r w : ℕ} {Γ K U V R start c ρ : ℝ}

theorem compact_rates (hr : 0<r) (hw : 0<w)
    (hc : 0≤c) (Γ₀ : 0≤Γ) (U₀ : 0≤U) (R₀ : 0≤R) (g : Γ≤c) (k : K≤c) (u : U≤c) (v : V≤c) (z : R≤c)
    (boot : start≤c) :
    WMI.PivotCache.ScaleLoop.Rates r w Γ K U V R ((r:ℝ)^ρ) c ∧
      start≤3*(c*(r*light r w ((r:ℝ)^ρ))) := by
  have rank : (1:ℝ)≤r := by exact_mod_cast hr
  have wide : (1:ℝ)≤w := by exact_mod_cast hw
  have l : 1≤light r w ((r:ℝ)^ρ) := by
    unfold light
    exact wide.trans (le_add_of_nonneg_right (by positivity))
  have h : 1≤heavy r w ((r:ℝ)^ρ) := by
    unfold heavy
    exact wide.trans (le_add_of_nonneg_right (by positivity))
  have s := le_mul_of_one_le_right hc l
  have t := le_mul_of_one_le_right hc h
  have i : 1≤(r:ℝ)*light r w ((r:ℝ)^ρ) :=
    one_le_mul_of_one_le_of_one_le rank l
  have x := le_mul_of_one_le_right hc i
  have y : 0≤c*((r:ℝ)*light r w ((r:ℝ)^ρ)) := by
    exact mul_nonneg hc ((by norm_num : (0:ℝ)≤1).trans i)
  refine ⟨⟨by positivity,hc,Γ₀,U₀,R₀,g.trans s,k.trans s,u.trans s,v.trans t,z.trans t⟩,?_⟩
  linarith only [boot,x,y]

end
end WMI.Cost.WideOuter.Reduced.Lifecycle


import WMI.SearchPriceChargeJoin

/-! Absorb exact non-numerical routing in the same cap-sensitive
envelope. The number of levels is the actual directory height. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Nested.Dispatch WMI.Search.Dual Finset
noncomputable section
variable {b r n h L : ℕ} {η factor : ℝ}

def trialUnit (r n h L : ℕ) (η : ℝ) :=
  (r:ℝ)^η*((n:ℝ)*Real.sqrt r*Real.sqrt h)/L

theorem trial_unit_floor (hr : 0<r) (hh : 0<h) (hη : 0≤η)
    (lanes : 0<L) (cap : (L:ℝ)≤4*Real.sqrt r) :
    (n:ℝ) ≤ 4*trialUnit r n h L η := by
  have lane : (0:ℝ)<L := by exact_mod_cast lanes
  have R : 1≤(r:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hr) hη
  have H : 1≤Real.sqrt h := Real.one_le_sqrt.mpr (by exact_mod_cast hh)
  unfold trialUnit
  rw [←mul_div_assoc]
  apply (le_div_iff₀ lane).mpr
  calc
    (n:ℝ)*L ≤ n*(4*Real.sqrt r) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = 4*((n:ℝ)*Real.sqrt r) := by ring
    _ ≤ 4*((n:ℝ)*Real.sqrt r*Real.sqrt h) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) H) (by positivity)
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
        (show (0:ℝ)≤(n:ℝ)*Real.sqrt r*Real.sqrt h by positivity) R) (by norm_num)

theorem trial_envelope (M : Bus b (Twin b)) (G : Grid b) (caps : Budget) (p : ℕ)
    (f : Frozen) (ss : List Seed) (bill : Call (Twin b) → ℕ)
    (localCharge : ∀ d < G.height, ∀ x∈callsAt caps (G.tree p) (Nested.full f) (Nested.roots ss) d,
      M.fee x.panel x.stream≤100*x.stream.length+bill x)
    (layer : ∀ d < G.height,
      (((callsAt caps (G.tree p) (Nested.full f) (Nested.roots ss) d).map bill).sum:ℝ) ≤
        factor * trialUnit r n h L η)
    (control : stageCheap G f ss caps p ≤ 65536*(G.height+1)^2*n)
    (hr : 0<r) (hh : 0<h) (hη : 0≤η) (lanes : 0<L) (cap : (L:ℝ)≤4*Real.sqrt r) :
    ((G.fee+charge M (G.tree p) f ss caps:ℕ):ℝ) ≤
      (262144*((G.height:ℝ)+1)^2+G.height*factor)*trialUnit r n h L η := by
  have meter := grid_meter M G caps p f ss bill localCharge
  have A : ((G.fee+charge M (G.tree p) f ss caps:ℕ):ℝ) ≤
      (stageCheap G f ss caps p:ℝ)+
        ∑ d∈range G.height, (((callsAt caps (G.tree p) (Nested.full f) (Nested.roots ss) d).map bill).sum:ℝ) := by
    exact_mod_cast meter
  refine A.trans ?_
  have S := sum_le_sum (s:=range G.height) (fun d hd => layer d (mem_range.mp hd))
  have S' : (∑ d∈range G.height, (((callsAt caps (G.tree p) (Nested.full f) (Nested.roots ss) d).map bill).sum:ℝ)) ≤
      G.height*(factor*trialUnit r n h L η) := by simpa using S
  have C : (stageCheap G f ss caps p:ℝ)≤65536*((G.height:ℝ)+1)^2*n := by exact_mod_cast control
  have N := trial_unit_floor (n:=n) hr hh hη lanes cap
  have D := mul_le_mul_of_nonneg_left N (by positivity : (0:ℝ)≤65536*((G.height:ℝ)+1)^2)
  nlinarith only [C,D,S']

end
end WMI.Search.Build

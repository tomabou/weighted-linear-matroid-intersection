import WMI.PivotTwinMeter

/-! # Side-independent price constants for the per-scale ledger -/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Cost WMI.PivotCache.Seed WMI.PivotCache.Bank
variable {F : Type} [Field F] {q g h : ℕ} {η : ℝ}
  {e : F ≃ Fin q}

noncomputable section

def chargedLanes (r n : ℕ) : ℝ := if r^3≤n then logUnit n else 1

theorem chargedLanes_le (r n : ℕ) : 0<chargedLanes r n ∧ chargedLanes r n≤logUnit n := by
  unfold chargedLanes
  split
  · exact ⟨Cost.L_pos n,le_rfl⟩
  · exact ⟨by norm_num,Cost.L_ge n⟩

def fixedOrdinary (q g h : ℕ) : ℝ := 36*(localFactor q (g+h):ℝ)

def fixedFull (P : Engines e η g h) : ℝ := max (P.D false) (P.D true)+4*(2*((g+h:ℕ):ℝ)+86)

theorem fixedFull_pos (P : Engines e η g h) : 0<fixedFull P := by
  have hd := (P.pos false).trans_le (le_max_left (P.D false) (P.D true))
  unfold fixedFull
  positivity

theorem unit_nonneg (P : Engines e η g h) (x : Bool) (r n : ℕ) : 0≤P.unit x r n := by
  unfold Engines.unit
  split
  · unfold pivotUnit
    have h := Cost.L_pos n
    positivity
  · positivity

theorem surcharge_nonneg (P : Engines e η g h) (x : Bool) (r n : ℕ) :
    0≤P.surcharge x r n := by
  have := P.pos x
  have hl := Cost.L_pos n
  unfold Engines.surcharge flushUnit flushRate flushFactor
  positivity

theorem side_le (x : Bool) : side g h x ≤ g+h := by cases x <;> simp [side]

theorem unit_rate (P : Engines e η g h) (x : Bool) (r n : ℕ) :
    P.unit x r n≤fixedOrdinary q g h*n*Real.sqrt r/chargedLanes r n := by
  have hf : (localFactor q (side g h x):ℝ)≤localFactor q (g+h) := by
    exact_mod_cast (show localFactor q (side g h x)≤localFactor q (g+h) by
      unfold localFactor
      have hS : 3*side g h x≤3*(g+h) := Nat.mul_le_mul_left _ (side_le x)
      omega)
  have hR : 36*(localFactor q (side g h x):ℝ)*n*Real.sqrt r≤
      fixedOrdinary q g h*n*Real.sqrt r := by unfold fixedOrdinary; gcongr
  by_cases hc : r^3≤n
  · simp only [Engines.unit,chargedLanes,ite_eq_left hc]
    unfold pivotUnit
    exact div_le_div_of_nonneg_right hR (Cost.L_pos n).le
  · simpa [Engines.unit,chargedLanes,hc] using hR

theorem surcharge_rate (P : Engines e η g h) (x : Bool) {r n : ℕ} (hrn : r≤n) :
    P.surcharge x r n≤3*fixedFull P*n*(r:ℝ)^(1+η)/chargedLanes r n := by
  have hF : flushFactor (side g h x) (P.D x)≤fixedFull P := by
    have hd : P.D x≤max (P.D false) (P.D true) := by
      cases x
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hs : (side g h x:ℝ)≤((g+h:ℕ):ℝ) := by exact_mod_cast side_le x
    unfold flushFactor fixedFull; linarith
  have hcols : (cols r n:ℝ)≤3*n := by
    exact_mod_cast (show cols r n≤3*n by unfold cols;omega)
  have hPow : 0≤(r:ℝ)^(1+η) := by positivity
  have hL := chargedLanes_le r n
  have hP := fixedFull_pos P
  have hC : flushFactor (side g h x) (P.D x)*(cols r n)*(r:ℝ)^(1+η)
      ≤3*fixedFull P*n*(r:ℝ)^(1+η) := by
    rw [show 3*fixedFull P*n= fixedFull P*(3*n) by ring]
    gcongr
  unfold Engines.surcharge flushUnit flushRate
  refine (div_le_div_of_nonneg_right hC (Cost.L_pos n).le).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) hL.1 hL.2

theorem unit_ledger (P : Engines e η g h) (x : Bool) {r n : ℕ}
    (hr : 0<r) (hη : 0≤η) :
    P.unit x r n≤fixedOrdinary q g h*(n+n*Real.sqrt r*((r:ℝ)^η/chargedLanes r n)) := by
  have hp : 1≤(r:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hr) hη
  have hL := (chargedLanes_le r n).1
  have hN : (n:ℝ)*Real.sqrt r ≤ (n:ℝ)*Real.sqrt r*(r:ℝ)^η :=
    le_mul_of_one_le_right (by positivity) hp
  have hM := div_le_div_of_nonneg_right hN hL.le
  have hR : fixedOrdinary q g h*n*Real.sqrt r/chargedLanes r n≤
      fixedOrdinary q g h*(n*Real.sqrt r*((r:ℝ)^η/chargedLanes r n)) := by
    have eqA : fixedOrdinary q g h*n*Real.sqrt r/chargedLanes r n =
      fixedOrdinary q g h*(n*Real.sqrt r/chargedLanes r n) := by ring
    have eqB : fixedOrdinary q g h*(n*Real.sqrt r*((r:ℝ)^η/chargedLanes r n)) =
      fixedOrdinary q g h*(n*Real.sqrt r*(r:ℝ)^η/chargedLanes r n) := by ring
    rw [eqA,eqB]
    exact mul_le_mul_of_nonneg_left hM (show 0≤fixedOrdinary q g h by unfold fixedOrdinary;positivity)
  exact (unit_rate P x r n).trans
    (hR.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (by unfold fixedOrdinary; positivity)))

theorem surcharge_ledger (P : Engines e η g h) (x : Bool) {r n : ℕ}
    (hr : 0<r) (hrn : r≤n) :
    P.surcharge x r n≤3*fixedFull P*(n+(n:ℝ)*r*((r:ℝ)^η/chargedLanes r n)) := by
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hp := fixedFull_pos P
  refine (surcharge_rate P x hrn).trans ?_
  rw [Real.rpow_add hr',Real.rpow_one]
  have eq : 3*fixedFull P*n*((r:ℝ)*(r:ℝ)^η)/chargedLanes r n=
    3*fixedFull P*(n*r*((r:ℝ)^η/chargedLanes r n)) := by ring_nf
  rw [eq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)

end
end WMI.PivotCache.Twin


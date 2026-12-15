import WMI.PivotRegisterFloor

/-!
# A local, two-rate interface for the digit subprogram

The lightweight rate pays for pivots, bookkeeping and accepted-cap square
roots. The heavier rate pays for grouped refreshes, exhaustion and one-time
layout costs. `rates` concerns only scalar inequalities; all machine traces
and charge disjointness are proved separately.
-/

namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}

variable {ρ σ : ℝ}

noncomputable def light (r n : ℕ) (ρ : ℝ) := (n:ℝ)+n*Real.sqrt r*ρ
noncomputable def heavy (r n : ℕ) (ρ : ℝ) := (n:ℝ)+n*r*ρ

structure Rates (P : Engines e η g h) (r n H y j : ℕ) (K R ρ σ : ℝ) : Prop where
  pos : 0≤ρ
  base : 0≤σ
  setup : (overhead P.reserve 8 y j r n+1:ℝ) ≤ σ*light r n ρ
  search : K ≤ σ*light r n ρ
  pivot : (unit P r n H 8:ℝ) ≤ σ*light r n ρ
  flush : dues P r n H false+dues P r n H true ≤ σ*heavy r n ρ
  fixed : fixedFee P r n H y j R ≤ σ*heavy r n ρ
  boot : (activateFee P r n H y j .boot:ℝ) ≤ σ*heavy r n ρ

omit [DecidableEq F] in
theorem Rates.normalized (V : Rates P r n H y j K R ρ σ) (hr : 0<r) :
    budget P r n H y j K R + 3*(σ*heavy r n ρ) ≤
      34*logCharge r*σ*(Real.sqrt r*heavy r n ρ + r*light r n ρ) := by
  have hρ := V.pos
  have hσ := V.base
  have l := logCharge_ge r
  have m : 0≤logCharge r := le_trans (by norm_num) l
  have hs : 1≤Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  have hv : 0≤σ*light r n ρ := by unfold light; positivity
  have hw : 0≤σ*heavy r n ρ := by unfold heavy; positivity
  have a := mul_le_mul_of_nonneg_left V.setup (by positivity : 0≤3*(r:ℝ))
  have b := mul_le_mul_of_nonneg_right V.search (by positivity : 0≤19*(r:ℝ)*logCharge r)
  have c := mul_le_mul_of_nonneg_left V.pivot (by positivity : 0≤12*(r:ℝ)*logCharge r)
  have d := mul_le_mul_of_nonneg_left V.flush (by positivity : 0≤22*Real.sqrt r*logCharge r)
  have e := mul_le_mul_of_nonneg_left V.fixed (by positivity : 0≤5*Real.sqrt r)
  have w₁ := mul_le_mul_of_nonneg_left l (by positivity : 0≤r*(σ*light r n ρ))
  have w₂ := mul_le_mul_of_nonneg_left l (by positivity : 0≤Real.sqrt r*(σ*heavy r n ρ))
  have w₃ := mul_le_mul_of_nonneg_right hs hw
  unfold budget
  linarith only [a,b,c,d,e,w₁,w₂,w₃,hw]

omit [DecidableEq F] in
theorem Rates.tariff (V : Rates P r n H y j K R ρ σ)
    {E : Type} {a₀ a₁ : Matrix (Fin r) E F} {c : GX.Scale a₀ a₁}
    {S : Cost.Scale r (n+r)} (paths : Successes c)
    (B : Buffers S paths.paths) :
    budget P r n H y j K R + 3*(σ*heavy r n ρ) ≤
      68*L r*σ*ledger B ρ := by
  have hρ := V.pos
  have hσ := V.base
  have hL := L_pos r
  have hb : 0≤logCharge r := le_trans (by norm_num) (logCharge_ge r)
  have hl : Real.sqrt r*heavy r n ρ + r*light r n ρ ≤ ledger B ρ := by
    refine le_trans ?_ (paths.tariff_floor B hρ)
    unfold light heavy
    have lt : (n:ℝ)≤((n+r:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n r
    gcongr
  have hc : 34*logCharge r ≤ 68*L r := by linarith only [logCharge_le r]
  exact (V.normalized S.rankPos).trans (mul_le_mul (mul_le_mul_of_nonneg_right hc hσ) hl
    (by unfold light heavy; positivity) (by positivity))

end WMI.PivotCache.Rebase.Register

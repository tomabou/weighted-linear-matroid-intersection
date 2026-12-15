import WMI.GXExportRaw
import WMI.PivotRegisterRates

/-! # Native restart cost on the actual per-digit rate -/
namespace WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

variable {ρ : ℝ} {C : ℕ}

theorem mass (hn : r≤n) (lanes : 1/(2:ℝ)^H ≤ 2*ρ) (mode : r*r ≤ n+r ∨ 1≤ρ) :
    ((volume r n (2^H)+r*r:ℕ):ℝ) ≤ 4 * heavy r n ρ := by
  have hp : 0<ρ := by linarith [show 0 < 1/(2:ℝ)^H by positivity]
  have wide : (r:ℝ) ≤ n := by exact_mod_cast hn
  have cut : ((n*r/2^H:ℕ):ℝ) * (2:ℝ)^H ≤ (n:ℝ)*r := by
    exact_mod_cast Nat.div_mul_le_self (n*r) (2^H)
  have units : ((n*r/2^H:ℕ):ℝ) ≤ (n:ℝ)*r*(2*ρ) := by
    refine ((le_div_iff₀ (by positivity : 0<(2:ℝ)^H)).mpr cut).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left lanes (by positivity)
  have extra : (r:ℝ)*r ≤ 2*((n:ℝ)+n*r*ρ) := by
    rcases mode with sm | sm
    · have : (r:ℝ)*r ≤ n+r := by exact_mod_cast sm
      linarith [show 0≤(n:ℝ)*r*ρ by positivity]
    have hmul := (mul_le_mul_of_nonneg_right wide (Nat.cast_nonneg (α:=ℝ) r)).trans
       (le_mul_of_one_le_right (by positivity) sm)
    linarith [show 0≤(n:ℝ)*r*ρ by positivity]
  unfold volume heavy
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  linarith

noncomputable def multiplier (q a C : ℕ) : ℝ := 4*(coefficient q a C : ℝ)

variable [DecidableEq F]

theorem repair_cost (miss : u.Restart z cap es) (stamp : Stamp u)
    (hn : r≤n) (hr : 2^H≤r) (hb : 2^H≤b) (h : b≤C*r)
    (lanes : 1/(2:ℝ)^H ≤ 2*ρ) (mode : r*r ≤ n+r ∨ 1≤ρ) :
    (repairFee q a b H u cap es : ℝ) ≤ multiplier q a C * L r * heavy r n ρ := by
  have fee : (repairFee q a b H u cap es : ℝ) ≤
      (coefficient q a C : ℝ) * L r * ((volume r n (2^H)+r*r : ℕ) : ℝ) := by
    unfold L
    exact_mod_cast raw (q:=q) (a:=a) miss stamp hn hr hb h
  have hp := L_pos r
  refine (fee.trans (mul_le_mul_of_nonneg_left (mass hn lanes mode) (by positivity))).trans_eq ?_
  unfold multiplier
  ring


end WMI.PivotCache.Rebase.Register.Export

import WMI.GXExportFixed
import WMI.GXExportWaves

/-! # One native restart: integer cost bound -/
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

open WMI.GX.Net.Lane.Stream

def coefficient (q a C : ℕ) := startup q a + 84*C + 400 + 32000 +
    1024*(q+1) + 160*(27000+36*C)

variable {C : ℕ}

theorem budget_native (h : b≤C*r) :
    Rate.budget r b ≤ (27000+36*C)*logUnit r := by
  have upper : (b-1).log2 ≤ C+logUnit r := by
    by_cases z : b-1=0
    · rw [z];simp
    have hcr : C*r < 2^(C+logUnit r) := by
      rw [pow_add]
      have : r+2 < 2^logUnit r := Nat.lt_log2_self
      exact (Nat.mul_le_mul_left C (by omega : r ≤ 2^logUnit r)).trans_lt
        (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _))
    exact ((Nat.log2_lt z).mpr (lt_of_le_of_lt (by omega) hcr)).le
  have ht := Nat.le_mul_of_pos_right C (by unfold logUnit;omega : 0<logUnit r)
  have h₁ := Rate.budget_bound r b
  unfold logUnit at *
  linarith only [ht,h₁,upper,Nat.zero_le (r+2).log2]

variable [DecidableEq F]

theorem fee_eq (stamp : Stamp u) :
    repairFee q a b H u cap es =
      scalar q a r n b + (leftTicks q r n H + rightTicks q r n H) +
      40*Stage.bankCost b (u,cap,es) := by
  have len : u.q.labels.length=n+r := by rw [stamp.labels,Solver.length]
  simp only [repairFee,Form.debit,Stage.adjustedCost,len,scalar]
  ac_rfl

theorem raw (miss : u.Restart z cap es) (stamp : Stamp u)
    (hn : r≤n) (hr : 2^H≤r) (hb : 2^H≤b) (h : b≤C*r) :
    repairFee q a b H u cap es ≤ coefficient q a C * logUnit r * (volume r n (2^H)+r*r) := by
  let V := volume r n (2^H)
  let W := logUnit r * (V+r*r)
  have hl := Nat.two_pow_pos H
  have hr₀ := hl.trans_le hr
  have ln : n≤V := Nat.le_add_right _ _
  have hh : H+1 ≤ logUnit r :=
    Nat.add_le_add_right ((Nat.le_log2 (n:=r+2) (by omega)).mpr (by omega)) _
  have both : V+r*r ≤ W := Nat.le_mul_of_pos_left _ (by unfold logUnit;omega)
  have a₀ := Nat.le_mul_of_pos_right (startup q a) (show 0<W by omega)
  have a₁ := h.trans (Nat.mul_le_mul_left _ (by omega : r ≤ W))
  have a₂ := (build_bound hr₀).trans (Nat.mul_le_mul_left _ (by omega : r*r≤W))
  have a₃ := Nat.mul_le_mul (allowance_bound hr₀) (show n≤V+r*r by omega)
  have a₄ := (export_cost (q:=q) hr hn).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) (show V≤V+r*r by omega))
  have a₅ := (bank_bound miss stamp hr₀ hn hb).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (budget_native h)) (show V≤V+r*r by omega))
  have a₆ := scalar_cost (q:=q) (a:=a) hr₀ hn (hl.trans_le hb)
  rw [fee_eq stamp,coefficient]
  dsimp only [W,V] at *
  linarith only [a₀,a₁,a₂,a₃,a₄,a₅,a₆]


end WMI.PivotCache.Rebase.Register.Export

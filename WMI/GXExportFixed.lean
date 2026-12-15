import WMI.GXExportRepair
import WMI.GXDictCost

/-! # Charging every address macro and scalar preprocessing scan -/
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

open WMI.GX.Net.Lane WMI.GX.Net.Physical.Book.Link.Build.Form

def startup (q a : ℕ) :=
  (Form.code (schedule q)).length+setup.length +
  (Form.code (Form.atlas q)).length+(Form.code (Form.close q)).length+
  ((Form.code (Form.source q a false)).length+(Form.code (Form.pair false)).length)+
  ((Form.code (Form.source q a true)).length+(Form.code (Form.pair true)).length)+1000

def scalar (q a r n b : ℕ) :=
  prepFee q b r n + (prepareCost q a b (n+r) r +
    (Physical.Book.Link.overhead (n+r) r b (2*(n+r+r)) + 484*(2*(n+r+r)+1)))

theorem scalar_cost (hr : 0<r) (hn : r≤n) (hb : 0<b) :
    scalar q a r n b ≤ startup q a + 84*b + 2*buildFee r + 100*allowance r*n := by
  have h : packets r b ≤ r := Rows.parts_le hb
  have h' : packets (n+r) b ≤ n+r := Rows.parts_le hb
  have a₀ := Nat.mul_le_mul_right (queryFee r) hn
  have a₁ := Nat.mul_le_mul_right (planes r) hn
  have a₂ := Nat.zero_le (n*queryFee r)
  have a₃ := Nat.zero_le (n*planes r)
  unfold scalar prepFee startup prepareCost activateCost directoryCost sideCost
    Atlas.amount Atlas.fee Plate.budget Plate.fee Ink.total
    Physical.Book.Link.overhead Physical.Book.Link.ticks Init.ticks Emit.cost Emit.ticks allowance
  simp only [Ink.target,Plate.roles,Physical.extent, Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_true,ite_false]
  linarith only [h,h',hr,hn,a₀,a₁,a₂,a₃]


end WMI.PivotCache.Rebase.Register.Export

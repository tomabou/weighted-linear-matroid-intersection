import WMI.GXExportVolume

/-! # A per-miss wave bound on exactly the charged bank computation -/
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

variable [DecidableEq F]

theorem bank_bound (miss : u.Restart z cap es) (stamp : Stamp u)
    (hr : 0<r) (hn : r≤n) (hb : 2^H≤b) :
    Stage.bankCost b (u,cap,es) ≤ 4*Rate.budget r b*volume r n (2^H) := by
  have nd : u.q.labels.Nodup := by rw [stamp.labels];exact inventory n r
  have len : u.q.labels.length=n+r := by rw [stamp.labels,Solver.length]
  have lim := miss.short hr nd
  have high : 0<b := (Nat.two_pow_pos H).trans_le hb
  have fr := (Rate.withMate r b).upper u.q.hl lim.1 lim.2.1 high hr (by omega)
  have row := row_clocks u.state u.q.hl lim.2.1 high (by omega)
  have n₀ : es.any (fun e => Search.cost e == .win) = false := by simpa using miss.2.1
  have base : Stage.bankCost b (u,cap,es) * b ≤
      Rate.budget r b * (u.q.labels.length*r+u.q.labels.length*b) := by
    simp only [Stage.bankCost,Stage.frontCost,Stage.maskedOne,n₀,Bool.false_eq_true,ite_false,
      Rate.budget,Nat.add_mul]
    refine Nat.add_le_add fr ?_
    refine (Nat.mul_le_mul_right _ (double _ _ _ _)).trans ?_
    rw [Nat.mul_assoc,Nat.mul_assoc 2]
    exact Nat.mul_le_mul_left _ row
  have here := (volume_covers (r:=r) (by omega : 0<n) (Nat.two_pow_pos H)).trans
    (Nat.mul_le_mul_left _ hb)
  have extra := Nat.mul_le_mul_right b (show n ≤ volume r n (2^H) from Nat.le_add_right _ _)
  have ha := Nat.mul_le_mul_right r hn
  have ht := Nat.mul_le_mul_right b hn
  apply Nat.le_of_mul_le_mul_right _ high
  refine base.trans ?_
  rw [len,Nat.mul_comm 4,Nat.mul_assoc (Rate.budget _ _) 4,Nat.mul_assoc (Rate.budget _ _)]
  apply Nat.mul_le_mul_left
  linarith only [here,extra,ha,ht]


end WMI.PivotCache.Rebase.Register.Export

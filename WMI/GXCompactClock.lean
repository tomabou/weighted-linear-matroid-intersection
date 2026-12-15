import WMI.GXCompactResume

/-! # Billing the actual retained-ground repair without pretending its word size shrank -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.GX.Net.Lane.Stream
variable [DecidableEq F] [DecidableEq E]

theorem split_fee (len : u.q.labels.length=n+r) :
    fee q a b H n u cap es =
      scalar q a r n b + (leftTicks q r n H + rightTicks q r n H) +
      40*Stage.bankCost b (u,cap,es) := by
  simp only [fee,Form.debit,Stage.adjustedCost,len,scalar]
  ac_rfl

variable [Fintype E]

theorem sweep_bound (miss : u.Restart z cap es) (labels : u.q.labels = List.ofFn σ.symm)
    (hr : 0<r) (hn : r≤n) (hb : 2^H≤b) :
    Stage.bankCost b (u,cap,es) ≤ 4*Rate.budget r b*volume r n (2^H) := by
  have nd : u.q.labels.Nodup := by rw [labels];exact List.nodup_ofFn.mpr σ.symm.injective
  have len : u.q.labels.length=n+r := by rw [labels,List.length_ofFn]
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



def fixed (q a j : ℕ) := startup q a+j+50+84+400+32000+2048*(q+1)+320*27000

theorem invoice (miss : u.Restart z cap es) (labels : u.q.labels = List.ofFn σ.symm)
    (hr : 0<r) (hn : r≤n) (hb : 0<b) :
    j+50+fee q a b 0 n u cap es ≤ fixed q a j * (logUnit r+b) * (n*r) := by
  have len : u.q.labels.length=n+r := by rw [labels,List.length_ofFn]
  let W := (logUnit r+b)*(n*r)
  have hm : n ≤ n*r := Nat.le_mul_of_pos_right _ hr
  have hrr := Nat.mul_le_mul_right r hn
  have hW : n*r≤W := Nat.le_mul_of_pos_left _ (by omega)
  have h₀ : 0<n*r := by omega
  have tv : volume r n (2^0) ≤ 2*(n*r) := by simp [volume];omega
  have a₀ := Nat.le_mul_of_pos_right (startup q a+j+50) (show 0<W by omega)
  have a₁ : b≤W := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ h₀)
  have a₂ := (build_bound hr).trans (Nat.mul_le_mul_left _ (hrr.trans hW))
  have a₃ := Nat.mul_le_mul ((allowance_bound hr).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ b))) hm
  have a₄ := (export_cost (q:=q) (H:=0) hr hn).trans
    (Nat.mul_le_mul_left _ (tv.trans (Nat.mul_le_mul_left _ hW)))
  have bill : Rate.budget r b ≤ 27000*(logUnit r+b) := by
    have := Rate.budget_bound r b
    have := Nat.log2_le_self (b-1)
    unfold logUnit;omega
  have a₅ := (sweep_bound (H:=0) miss labels hr hn hb).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ bill) tv)
  have a₆ := scalar_cost (q:=q) (a:=a) hr hn hb
  rw [split_fee len,fixed]
  dsimp only [W] at *
  linarith only [a₀,a₁,a₂,a₃,a₄,a₅,a₆]

end WMI.PivotCache.Rebase.Register.Generic

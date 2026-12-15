import WMI.GXExportRepair

/-! # Packed transfer and transpose costs, including both padded final rows -/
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

def volume (r n l : ℕ) := n+n*r/l

theorem volume_covers {l : ℕ} (hn : 0<n) (hl : 0<l) :
    n*r ≤ volume r n l * l := by
  have := Nat.mod_add_div (n*r) l
  have := Nat.mod_lt (n*r) hl
  have := Nat.le_mul_of_pos_left l hn
  rw [volume,Nat.add_mul,Nat.mul_comm (n*r/l)]
  omega

theorem volume_packets {l : ℕ} (hl : 0<l) (hr : l≤r) (hn : r≤n) :
    (n+r)*Rows.parts r l ≤ 4*volume r n l ∧
    r*Rows.parts (n+r) l ≤ 3*volume r n l ∧
    (n+r)*r/l ≤ 2*volume r n l := by
  have here := volume_covers (r:=r) (by omega : 0<n) hl
  have c₀ : Rows.parts r l * l ≤ r+l := (Lane.covers _ _ hl).2
  have c₁ : Rows.parts (n+r) l * l ≤ n+r+l := (Lane.covers _ _ hl).2
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hl
    rw [Nat.mul_assoc]
    have z := Nat.mul_le_mul (show n+r≤2*n by omega) (c₀.trans (by omega : r+l≤2*r))
    linarith only [z,here]
  · apply Nat.le_of_mul_le_mul_right _ hl
    rw [Nat.mul_assoc]
    have z := Nat.mul_le_mul_left r (c₁.trans (by omega : n+r+l≤3*n))
    linarith only [z,here]
  · apply Nat.le_of_mul_le_mul_right _ hl
    have z := (Nat.div_mul_le_self ((n+r)*r) l).trans
      (Nat.mul_le_mul_right r (show n+r≤2*n by omega))
    linarith only [z,here]

theorem export_cost (hr : 2^H≤r) (hn : r≤n) :
    leftTicks q r n H + rightTicks q r n H ≤
      1024*(q+1)*(H+1)*volume r n (2^H) := by
  have hl := Nat.two_pow_pos H
  have a : n ≤ volume r n (2^H) := Nat.le_add_right _ _
  obtain ⟨x,y,z⟩ := volume_packets hl hr hn
  let W := volume r n (2^H)
  have base : 1 ≤ W := by omega
  have h : (n+r)*r/(2^H)+(n+r)+r+2^H ≤ 6*W := by omega
  have c₀ := Nat.mul_le_mul_left q x
  have c₁ := Nat.mul_le_mul_left q y
  have c₂ := Nat.mul_le_mul_left q (Nat.mul_le_mul_right (H+1) h)
  have c₃ := Nat.le_mul_of_pos_right W (Nat.succ_pos H)
  have c₄ := Nat.mul_le_mul_left q c₃
  unfold leftTicks rightTicks pullTicks Select.ticks Rows.stride Planes.costPlane
    Compact.ticks Compact.lineTicks
  have c₅ := Nat.zero_le (q*(H+1)*W)
  rw [Nat.succ_eq_add_one] at c₃ c₄
  dsimp only [W] at *
  linarith only [base,hn,a,x,y,c₀,c₁,c₂,c₃,c₄,c₅]


end WMI.PivotCache.Rebase.Register.Export

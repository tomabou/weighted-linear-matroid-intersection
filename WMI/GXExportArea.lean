import WMI.GXSelectField
import WMI.GXFormJump

/-! # Physical placement of the temporary gathered and transposed blocks -/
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

def scale (r n : ℕ) := n+r+r+5
def pad (r n q : ℕ) := scale r n ^ 3 * (2*q+2)
def middle (P : Engines e η g h) (r n b : ℕ) := (plan P r n b).base + pad r n q
def tile (P : Engines e η g h) (r n b : ℕ) := middle P r n b + pad r n q
def high (P : Engines e η g h) (r n b : ℕ) := tile P r n b + pad r n q

theorem pad_cap (hn : r ≤ n) (hpos : 0 < n) : 3*pad r n q ≤ (n+2)^(q+9) := by
  have hx : scale r n ≤ (n+2)^2 := by unfold scale;nlinarith
  have ht : scale r n ^ 3 ≤ (n+2)^6 := by
    simpa only [←pow_mul] using Nat.pow_le_pow_left hx 3
  have hq : 3*(2*q+2)≤(n+2)^(q+3) := by
    have : q+2 ≤ (n+2)^(q+1) :=
      (Nat.lt_two_pow_self (n:=q+1)).trans_le (Nat.pow_le_pow_left (by omega) _)
    rw [show q+3=(q+1)+2 by omega,pow_add]
    exact (show 3*(2*q+2) ≤ (q+2)*6 by omega).trans (Nat.mul_le_mul this (by nlinarith))
  unfold pad
  rw [mul_left_comm,show q+9=6+(q+3) by omega,pow_add]
  exact Nat.mul_le_mul ht hq

theorem high_cap (P : Engines e η g h) (old : Twin.Space q r n g h) (hb : 0<b) :
    high P r n b < ptr (P.tier (q+25)) n := by
  have small : (plan P r n b).stop < ptr (P.tier (q+16)) n := Rack.before_tier P old hb
  have base : (plan P r n b).base < ptr (P.tier (q+16)) n := by
    unfold Rack.Layout.stop Rack.Layout.limit Rack.Layout.time at small;omega
  have padle := pad_cap (q:=q) old.rank (old.pos.trans_le old.rank)
  have size : 3*pad r n q ≤ ptr (P.tier (q+16)) n :=
    padle.trans (Nat.pow_le_pow_right (by omega) (by unfold Engines.tier;omega))
  have twice : 2*ptr (P.tier (q+16)) n ≤ ptr (P.tier (q+25)) n := by
    unfold ptr
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 2≤n+2 by omega)).trans (by
      rw [←Nat.pow_succ];exact Nat.pow_le_pow_right (by omega) (by unfold Engines.tier;omega))
  unfold high tile middle
  omega

theorem lane_fit (hw : 2^H≤logUnit (Seed.cols r n)) : 2^H ≤ scale r n := by
  unfold logUnit Seed.cols at hw
  have le : (r+(n+r)+2).log2 ≤ r+(n+r)+2 :=
    (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le (by omega))).le
  unfold scale;omega

theorem pad_fit (hw : 2^H≤logUnit (Seed.cols r n)) {m l : ℕ}
    (hm : m < scale r n) (hl : l ≤ scale r n) :
    m*Rows.stride l q (2^H) ≤ (Planes.Z m H*2^H+1)*(Planes.Z l H*q) ∧
    (Planes.Z m H*2^H+1)*(Planes.Z l H*q)+q ≤ pad r n q := by
  have span := lane_fit hw
  let A := scale r n
  refine ⟨Nat.mul_le_mul_right _ ((Rect.cover m _ (Nat.two_pow_pos H)).trans
    (Nat.le_add_right _ _)),?_⟩
  have up : Planes.Z m H*2^H+1 ≤ A^2 := by
    have hm' : Planes.Z m H < A := (Rows.parts_le (Nat.two_pow_pos H)).trans_lt hm
    have eq := Nat.mul_le_mul hm' span
    rw [Nat.succ_mul] at eq
    change _≤ A*A at eq
    have := Nat.two_pow_pos H
    rw [sq];omega
  have col : Planes.Z l H*q ≤ A*q :=
    Nat.mul_le_mul_right _ ((Rows.parts_le (Nat.two_pow_pos H)).trans hl)
  have eq := Nat.mul_le_mul up col
  rw [←Nat.mul_assoc (A^2) A q,←Nat.pow_succ] at eq
  change _ ≤ A^3*q at eq
  have hq : q ≤ A^3 * q := Nat.le_mul_of_pos_left _ (by dsimp [A,scale];positivity)
  unfold pad
  rw [Nat.mul_add,←Nat.mul_assoc _ 2 q,Nat.mul_comm _ 2,Nat.mul_assoc]
  change _ ≤ 2*(A^3*q)+2*A^3
  omega

end WMI.PivotCache.Rebase.Register.Export

import WMI.StepColumnFee
import WMI.PivotResidentEnvelope
import WMI.PivotResidentOrdered

/-! # Charging the pair of physical re-layouts

Each transposition is billed on complete tiles, including the price of
the last padded tile.  No exact divisibility of a row or a column is used.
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

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset WMI.Packed WMI.StepTranspose
variable [DecidableEq F] {orig : State b} {C : ℕ} {K R : ℝ} 
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}

namespace SortedStep
variable {ρ : ℝ}
set_option maxHeartbeats 1300000

open WMI.PivotCache.TwinDual.Recode
theorem lane_sqrt (hr : 0<r) (hn : r≤n) (mode : Full.Mode n r Q) :
    (2:ℝ)^depth r n Q ≤ 4 * Real.sqrt r := by
  unfold depth
  split
  next =>
    have h := (Real.one_le_sqrt (x:=r)).mpr (by exact_mod_cast hr)
    simp only [pow_zero]
    linarith
  next h =>
    have h' : (2:ℝ)^(logUnit n).log2 ≤ L n := by
      unfold L
      exact_mod_cast Nat.log2_self_le (show logUnit n≠0 by unfold logUnit;omega)
    exact h'.trans (L_middle (hr.trans_le hn) (mode.resolve_left h))

theorem transpose_cost (D : Dyadic r n H ρ) (q : ℕ) :
    (ColumnRecode.debit q H r (Seed.cols r n):ℝ) ≤ (114+224*q)*16*L r*heavy r n ρ := by
  let m := Seed.cols r n
  let T := r*m/(2^H)+r+m+2^H
  have l := D.lanes
  have h := D.width
  have s : m≤3*n := by unfold m Seed.cols;omega
  have bound : T*2^H ≤ 8*r*n := by
    have w := Nat.div_mul_le_self (r*m) (2^H)
    have z := Nat.mul_le_mul_left r s
    have z₀ := Nat.mul_le_mul_left r (l.trans h)
    have z₁ := Nat.mul_le_mul s l
    have z₂ := Nat.mul_le_mul l (l.trans h)
    unfold T
    simp only [Nat.add_mul]
    nlinarith only [w,z,z₀,z₁,z₂]
  have paid : (ColumnRecode.debit q H r m:ℝ)*2^H ≤ (114+224*q)*(8*r*n)*L r := by
    have z := Nat.mul_le_mul (Nat.mul_le_mul_left (114+224*q) bound) D.level
    have w := Nat.mul_le_mul_right (2^H) (ColumnRecode.debit_le q H r m)
    unfold L
    exact_mod_cast w.trans (by unfold T at z;convert z using 1;ring)
  have ℓ := L_pos r
  have ratio := mul_le_mul_of_nonneg_left D.ratio
    (show (0:ℝ) ≤ (114+224*q)*(8*r*n)*L r by positivity)
  rw [←mul_div_assoc,mul_one] at ratio
  have e := ((le_div_iff₀ (by positivity)).mpr paid).trans ratio
  unfold heavy
  linarith only [e,show 0≤(114+224*(q:ℝ))*L r*n by positivity]

noncomputable def updateRate (P : Engines e η g h) (C Q : ℕ) :=
  Export.multiplier q (e 0).val C + (2*slot P+3200) +
    2*(54+3*(Q+4))+ (g+h+2*slot P+258) + 2*(114+224*q)*16

theorem fill (D : Dyadic r n H ρ) :
    (n:ℝ) ≤ L r * heavy r n ρ := by
  have w := L_ge r
  have hp := D.nonneg
  exact le_trans (le_add_of_nonneg_right (show 0≤(n:ℝ)*r*ρ by positivity))
    (le_mul_of_one_le_left (by positivity) w)

theorem height_fee (Q : ℕ) (pos : 0<n) : Height.clocks Q n ≤ (54+3*(Q+4))*n := by
  have A := Height.clocks_bound Q n
  have B := Nat.log2_le_self (n+2)
  have hh : 3*(Q+4)≤3*(Q+4)*n := Nat.le_mul_of_pos_right _ pos
  unfold logUnit at A
  rw [Nat.add_mul]
  omega

omit [DecidableEq F] in
theorem update_rate (P : Engines e η g h) (C Q : ℕ) (D : Dyadic r n H ρ) :
    updateFee P C Q H r n ρ ≤ updateRate P C Q * L r * heavy r n ρ := by
  let j := slot P
  have hh := D.pos.trans_le D.width
  have extra : 2*price r n j + Height.clocks Q n +
      (g+h+2*j+258+Height.clocks Q n) ≤
      ((2*j+3200)+2*(54+3*(Q+4))+(g+h+2*j+258))*n := by
    have d := linear D.pos D.width j
    have e := height_fee Q hh
    have w := Nat.le_mul_of_pos_right (g+h+2*j+258) hh
    nlinarith only [d,e,w]
  have u := mul_le_mul_of_nonneg_left (fill D)
    (by positivity : 0≤(((2*j+3200)+2*(54+3*(Q+4))+(g+h+2*j+258):ℕ):ℝ))
  have h₀ := (Nat.cast_le (α:=ℝ)).mpr extra
  rw [Nat.cast_mul] at h₀
  have h₁ := h₀.trans u
  have h₂ := transpose_cost D q
  unfold updateFee allowance installFee Place.fixedFee updateRate
  change (Export.multiplier q (e 0).val C:ℝ)*L r*heavy r n ρ +
    ((2*price r n j+Height.clocks Q n:ℕ):ℝ) +
    ((g+h+2*j+258+2*ColumnRecode.debit q H r (Seed.cols r n)+Height.clocks Q n:ℕ):ℝ) ≤ _
  push_cast at h₁ ⊢
  unfold j at *
  linarith only [h₁,h₂]

end WMI.PivotCache.Rebase.Register.SortedStep

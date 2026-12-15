import WMI.CostReducedPrimitiveFees
import WMI.PivotReverseMirrorGuard

/-! A compact rank cutoff pays for a full mirrored rebuild with plain
scalar packing. This is separate from the dimension-sharp full case. -/
namespace WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.Packed WMI.StepTranspose
open WMI.PivotCache WMI.PivotCache.Bank WMI.PivotCache.TwinDual
open WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register

noncomputable section
variable {F : Type} [Field F] {q g h r k y j b : ℕ} {e : F ≃ Fin q} {η : ℝ}
variable {B : Twin.Engines e η g h}

def rebuildC (q h : ℕ) := 2*h+100+650*q+30

theorem rebuild_le (q h r k : ℕ) :
    ReverseMirror.rebuildFee q h r (Seed.cols r k) 0≤rebuildC q h*(w r k)^2 := by
  have a : 1≤w r k := by unfold w;omega
  have b : r≤w r k := by unfold w;omega
  have C : Seed.cols r k≤2*w r k := by unfold Seed.cols w;omega
  have up := (Rows.parts_le (n:=Seed.cols r k) (Nat.two_pow_pos 0)).trans C
  have W : w r k≤(w r k)^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ a
  have H : r*(10+Rows.parts (Seed.cols r k) (2^0)*(11+7*q))≤(32+14*q)*(w r k)^2 := by
    have C := Nat.mul_le_mul_right (11+7*q) up
    have J := Nat.le_mul_of_pos_right 10 a
    calc
      _ ≤ w r k*((32+14*q)*w r k) := by
        apply Nat.mul_le_mul b
        rw [show (32+14*q)*w r k=10*w r k+(2*w r k)*(11+7*q) by ring]
        exact Nat.add_le_add J C
      _ = _ := by ring
  have R := refresh q r k
  have P := Nat.le_mul_of_pos_right (2*h+89) (a.trans W)
  have Q : (2*h+89)+(32+14*q)*(w r k)^2+630*q*(w r k)^2≤rebuildC q h*(w r k)^2 := by
    have m : 2*h+89+(32+14*q)+630*q≤rebuildC q h := by unfold rebuildC;omega
    calc
      _ ≤ (2*h+89)*(w r k)^2+(32+14*q)*(w r k)^2+630*q*(w r k)^2 :=
        Nat.add_le_add_right (Nat.add_le_add_right P _) _
      _ = (2*h+89+(32+14*q)+630*q)*(w r k)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right ((w r k)^2) m
  unfold ReverseMirror.rebuildFee PriorityRows.ticks
  omega

noncomputable def fullC (B : Twin.Engines e η g h) :=
  2*B.D false+2*B.D true + 6*((g:ℝ)+h)+260+1260*q+rebuildC q h

theorem flush_le (B : Twin.Engines e η g h) (hr : 0<r) (hη : η≤1) :
    Resident.fullFee B r k 0+ReverseMirror.rebuildFee q h r (Seed.cols r k) 0 ≤
      fullC B*(w r k:ℝ)^3 := by
  have h₀ := higher (B:=B) false hr hη (k:=k)
  have h₁ := higher (B:=B) true hr hη (k:=k)
  have X : (1:ℝ)≤w r k := by exact_mod_cast (show 1≤w r k by unfold w;omega)
  have h₂ : (ReverseMirror.rebuildFee q h r (Seed.cols r k) 0:ℝ) ≤
      (rebuildC q h:ℝ)*(w r k:ℝ)^3 :=
    (by exact_mod_cast rebuild_le q h r k :
      (ReverseMirror.rebuildFee q h r (Seed.cols r k) 0:ℝ)≤(rebuildC q h:ℝ)*(w r k:ℝ)^2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ X (by decide)) (by positivity))
  unfold Resident.fullFee fullC
  linarith only [h₀,h₁,h₂]

end
end WMI.Cost.WideOuter.Reduced.PrimitiveFee


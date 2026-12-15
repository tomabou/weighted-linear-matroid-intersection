import WMI.PivotPlaneVRefine
import WMI.PackedLocate
import WMI.PivotUCall

/-! # Exact clock and final atomic activation of a packed pivot -/
namespace WMI.PivotCache.PackedCommit
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.FlushBoot
variable {F : Type} [Field F] {b q r n L raw : ℕ}
  {s : State b} {e : F ≃ Fin q} {C : Cache F r n} {hL : 0<L} {hb : L≤b}

def enable : List Op := [.lit 94 1,.alu .add 85 85 94]

def enabled (s : State b) := execute enable s

theorem enabled_mem (s : State b) : (enabled s).mem=s.mem := rfl

theorem enabled_count {k : ℕ} (h : s.reg 85=word b k) :
    (enabled s).reg 85=word b (k+1) := by
  change Bin.eval .add (s.reg 85) (word b 1) = _
  rw [h,wAdd]

theorem saves (z : Reg) (h85 : z ≠ 85) (h94 : z ≠ 94) :
    Rows.saves z (block enable) = true := by
  simp [enable,block,Rows.saves,Rows.silent,h85,h94]

omit [Field F] in
theorem count_le (h : C.history.length < Cost.blockSize r) :
    C.history.length ≤ r := by
  unfold Cost.blockSize at h
  have := Nat.sqrt_le_self r
  omega

theorem charged (q k r n L enter : ℕ) (hL : 0<L) (henter : enter<n) (hr : 0<r) :
    4+(11+(PlaneVAppend.cost q k (Rows.parts n L)+(6+5*(enter/L))))+
      (4+UCall.ticks q r k)+2+1 ≤
      (200+43*q+24*q*q)*(r+Rows.parts n L)*(k+1) := by
  let p := Rows.parts n L
  have hp : 0<p := by unfold p; rw [Rows.parts_step (by omega : 0<n) hL]; omega
  have hv := PlaneVRefine.cost_bound q k p hp
  have hu := UCall.cost_bound q r k hr
  have hd := Locate.covers_clock hL henter
  change 6+5*(enter/L) ≤ 5*p+1 at hd
  change 4+(11+(PlaneVAppend.cost q k p+(6+5*(enter/L))))+(4+UCall.ticks q r k)+2+1 ≤
    (200+43*q+24*q*q)*(r+p)*(k+1)
  let A := 67+28*q+24*q*q
  let B := 115+15*q
  let D := 200+43*q+24*q*q
  have hav : A*(k+1)*p+5*p ≤ D*p*(k+1) := by
    have hA : A+5≤D := by unfold A D; omega
    have hAp := Nat.mul_le_mul_right (p*(k+1)) hA
    have hle : 5*p≤(5*p)*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
    calc
      _ ≤ (A+5)*(p*(k+1)) := by
        have eq : (A+5)*(p*(k+1))=A*(k+1)*p+(5*p)*(k+1) := by ring
        rw [eq]
        exact Nat.add_le_add_left hle _
      _ ≤ D*p*(k+1) := by rw [Nat.mul_assoc]; exact hAp
  have hab : B*r*(k+1)+23 ≤ D*r*(k+1) := by
    have hA : B+23≤D := by unfold B D; omega
    have hAp := Nat.mul_le_mul_right (r*(k+1)) hA
    have hle : 23≤23*(r*(k+1)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hr (by omega))
    calc
      _ = B*(r*(k+1))+23 := by rw [Nat.mul_assoc]
      _ ≤ (B+23)*(r*(k+1)) := by
        have eq : (B+23)*(r*(k+1))=B*(r*(k+1))+23*(r*(k+1)) := by ring
        rw [eq]
        exact Nat.add_le_add_left hle _
      _ ≤ D*r*(k+1) := by rw [Nat.mul_assoc]; exact hAp
  change PlaneVAppend.cost q k p ≤ A*(k+1)*p at hv
  change UCall.ticks q r k ≤ B*r*(k+1) at hu
  change _ ≤ D*(r+p)*(k+1)
  rw [show D*(r+p)*(k+1)=D*r*(k+1)+D*p*(k+1) by ring]
  omega

end WMI.PivotCache.PackedCommit


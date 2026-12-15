import WMI.CostReducedMaterialize
import WMI.CostWideFull

namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.WideFull
variable {F : Type} {b q r n d P G : ℕ} {e : F → Fin q} {a : Problem F r n}
variable {s : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ WMI.Cost.Wide.Kept keep}

theorem compact_room (hr : 0<r) (wide : Mode n r q) {k : ℕ} (hk : k≤r*r) :
    scratch r k+k+r≤scratch r n := by
  have exp : 3≤3*(q+4) := by omega
  have hN : r^3<n := (Nat.pow_le_pow_right hr exp).trans_lt wide.1
  by_cases h : r=1
  · subst r
    simp [scratch,right,left] at *
    omega
  have h₂ : 2≤r := by omega
  have z : r≤r*r := by
    simpa using (Nat.mul_le_mul_left r (show 1≤r by omega))
  have p : r*r+r≤r^3 := calc
    r*r+r ≤ r*r+r*r := Nat.add_le_add_left z _
    _ = 2*(r*r) := by ring
    _ ≤ r*(r*r) := Nat.mul_le_mul_right _ h₂
    _ = r^3 := by ring
  have kr : k+r≤n := (Nat.add_le_add_right hk _).trans (p.trans hN.le)
  have hmono : scratch r (k+r)≤scratch r n := by
    have H := Nat.mul_le_mul_left r kr
    unfold scratch right left
    omega
  have hK := Nat.le_mul_of_pos_left (r*r) (by decide : 0<2)
  calc
    scratch r k+k+r ≤ scratch r (k+r) := by
      unfold scratch right left
      rw [Nat.mul_add]
      omega
    _ ≤ _ := hmono

theorem material_wide (I : Located.Image s e a d P G lab) (hr : 0<r) (wide : Mode n r q) :
    ∃ t, Exec materialize s (materialTicks r keep.card) t ∧ Prepared t e a d lab ∧
      (∀ z : Reg, 190≤z.val → t.reg z=s.reg z) ∧
      (∀ z : Word b, scratch r keep.card+keep.card+r≤z.val → t.mem z=s.mem z) :=
  material_exec I hr (compact_room hr wide (by simpa [pow_two] using I.small))

end WMI.Cost.WideOuter.Reduced

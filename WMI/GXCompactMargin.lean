import WMI.PivotTwinVQueue

/-! A compact profile of n+1 words can be mirrored immediately below
the outer spills, strictly beyond the two live transpose revisions,
the priority mirrors, and the step-directory slab. -/
namespace WMI.PivotCache.TwinDual.PlaceFixed
open WMI.RAM WMI.Contract WMI.Packed WMI.StepTranspose WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side)
variable {F : Type} [Field F] {b q r n H g h : ℕ}
  {e : F ≃ Fin q} {η : ℝ}

theorem slab_margin (P : Engines e η g h) (S : Twin.Space q r n g h) :
    slabBase P n 5+n+3≤P.cell n := by
  let A := n+2
  let B := slabWidth q n
  have hr := S.pos
  have hn := S.rank
  have hA : 3≤A := by unfold A;omega
  have hE : q+9≤edge P := by
    have eq : edge P = h+Twin.grid q h+P.lease true := by
      unfold edge Engines.reserve Bank.next Twin.grid;omega
    rw [eq]
    have := S.right
    unfold Twin.grid Mirror.degree Start.degree
    omega
  have hB : n+2 ≤ B := by
    exact (show n+2 ≤ (n+2)^1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h₀ : 9≤A^2 := Nat.pow_le_pow_left hA 2
  have h₁ := Nat.mul_le_mul_right B h₀
  have h₂ : A^(q+9)≤X P n := Nat.pow_le_pow_right (by omega) hE
  have he : A^2*B=A^(q+9) := by
    change A^2*A^(q+7)=A^(q+9)
    rw [←pow_add]
    congr 1
    omega
  rw [he] at h₁
  have h₃ := Nat.mul_le_mul_right (X P n) hA
  rw [cell_eq]
  change 2*X P n+5*B+n+3≤A*X P n
  omega

theorem slab_entry (P : Engines e η g h) (S : Twin.Space q r n g h) :
    slabBase P n 5 ≤ P.cell n-3-n ∧
    VBank.top P n ≤ P.cell n-3-n ∧
    P.cell n-3-n+(n+1) = P.cell n-2 := by
  have h := slab_margin P S
  unfold VBank.top slabBase at *
  omega

end WMI.PivotCache.TwinDual.PlaceFixed

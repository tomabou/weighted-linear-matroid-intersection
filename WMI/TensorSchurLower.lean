import WMI.TensorResidualInverse
import WMI.TensorSchurCoeffBridge

/-! The verified scalar gather's bottom rows are exactly the left operand
of the economic Schur-coefficient product. No new scalar copy is needed. -/
namespace WMI.TensorPrune.SchurLower
open WMI.RAM WMI.Packed WMI.PivotCache.Word
open WMI.TensorPrune.GatherSetup WMI.TensorPrune.AugmentBridge
variable {F : Type} [Field F] {b q m k w : ℕ} {s : State b}

def bottom (M : Matrix (Fin (2*m)) (Fin k) F) : Matrix (Fin m) (Fin k) F :=
  M.submatrix (fun r => (Fin.natAdd m r).cast (by omega)) id

omit [Field F] in
theorem bottom_image (e : F ≃ Fin q) (M : Matrix (Fin (2*m)) (Fin k) F)
    (H : SelectLoop.Read e s (geo q w m k) M.row) :
    SchurCoefficients.Image e s (SchurCoeffBridge.leftAt w m k) (bottom M) := by
  intro i j
  let i' : Fin (2*m) := (Fin.natAdd m i).cast (by omega)
  have hi := H i'
  let j' : Fin (List.ofFn (M.row i')).length := ⟨j.val,by simp⟩
  have he := GaussReduce.cell hi j'
  change s.mem (word b (sourceAt w k+(m+i.val)*k+j.val)) =
    enc e b ((List.ofFn (M.row i'))[j.val]) at he
  rw [List.getElem_ofFn,Nat.add_mul] at he
  simpa only [bottom,SchurCoeffBridge.leftAt,Matrix.submatrix_apply,id_eq,Matrix.row,←Nat.add_assoc] using he

theorem exec (e : F ≃ Fin q) (P : Pointers s q w m k) (T : ROM e s w m k)
    (M : Matrix (Fin (2*m)) (Fin k) F) (J : Gauss.Square F k)
    (H : SelectLoop.Read e s (geo q w m k) M.row)
    (HJ : GaussImage.Holds e s (augmentedAt q w m k) 1 J)
    (hm : m<2^b) (hk : k<2^b) (fit : SchurCoeffBridge.targetAt q w m k+m*k≤2^b) :
    ∃ t, Exec (SchurCoeffBridge.command e) s (SchurCoeffBridge.ticks m k) t ∧
      Broadcast.Raw e t (SchurCoeffBridge.targetAt q w m k) (bottom M*J) ∧
      Row.Frame s t (SchurCoeffBridge.targetAt q w m k) (m*k) ∧
      (∀ r : Reg, r.val<120 ∨ 143<r.val → t.reg r=s.reg r) := by
  obtain ⟨t,h,img,_,_,_,fr⟩ := SchurCoeffBridge.exec e P T hm hk fit (bottom M) J
    (bottom_image e M H) HJ
  exact ⟨t,h,img,fr,fun r hr => Rows.saved h r (SchurCoeffBridge.saves e r hr)⟩

end WMI.TensorPrune.SchurLower

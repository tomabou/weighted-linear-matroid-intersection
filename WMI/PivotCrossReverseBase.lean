import WMI.PivotCrossReverseData
import WMI.StepTransposePlanes
import WMI.PivotFlushBoot

/-! # Rebuild the reverse baseline at rebase or a real cache flush
The numerical baseline stays read-only across all non-flushing pivots.
The actual all-plane transpose changes only its padded output slab and
tile workspace. Guard/tail bits outside live rank columns are not read
as field symbols by the reverse cut.
-/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
variable {F : Type} [Field F] {b q r n H p d tile ubase : ℕ} {s : State b}
  {e : F ≃ Fin q} {C : Cache F r n}

theorem base_image (hB : 2^H≤b)
    (I : PlaneFlush.StateOf e C s (Nat.two_pow_pos H) hB p (Rows.stride n q (2^H)) 0) :
    Planes.FieldImage e s p H r n hB (fun i j => C.base i j) := by
  intro i j
  have x := I i j
  rw [ite_eq_right (Nat.not_lt_zero _)] at x
  change Enc (Image.codec e) s (word b (p+i.val*Rows.stride n q (2^H)+(j.val/(2^H))*q))
    ⟨j.val%(2^H),(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le hB⟩ (C.base i j) at x
  unfold Rect.slot
  unfold Rows.stride at x
  convert x using 2; ring

def refreshCharge (q r n H : ℕ) := q*Planes.costPlane r n H

theorem refresh (A : Planes.Args s p d tile q H r n) (R : Planes.Room b q p d tile H r n)
    (I : PlaneFlush.StateOf e C s (Nat.two_pow_pos H) R.lanes p (Rows.stride n q (2^H)) 0)
    (text : (Planes.code q).span<2^b) :
    ∃ t k, Exec (Planes.code q) s k t ∧
      RAM.run (compile (Planes.code q)) (k+1) (word b 0) s=some t ∧
      k≤refreshCharge q r n H ∧ Planes.Frame s t d tile q H r n ∧
      BaseTranspose e C t d (2^H) (Nat.two_pow_pos H) R.lanes := by
  obtain ⟨t,k,exec,clock,frame,out⟩ := Planes.field_exec e A R (fun i j => C.base i j) (base_image R.lanes I)
  refine ⟨t,k,exec,exec.run_compile text,clock,frame,?_⟩
  intro i j
  have x := out i j
  change Enc (Image.codec e) t (Rect.slot b d q (Rows.parts r (2^H)) i.val (j.val/(2^H)))
    ⟨j.val%(2^H),(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le R.lanes⟩ (C.base j i) at x
  unfold Rect.slot at x
  unfold Rows.stride
  convert x using 2; ring

theorem refresh_flushed (A : Planes.Args s p d tile q H r n)
    (R : Planes.Room b q p d tile H r n)
    (I : PlaneFlush.StateOf e C.flush s (Nat.two_pow_pos H) R.lanes p (Rows.stride n q (2^H)) 0)
    (text : (Planes.code q).span<2^b) :
    ∃ t k, Exec (Planes.code q) s k t ∧
      RAM.run (compile (Planes.code q)) (k+1) (word b 0) s=some t ∧
      k≤refreshCharge q r n H ∧ Planes.Frame s t d tile q H r n ∧
      BaseTranspose e C.flush t d (2^H) (Nat.two_pow_pos H) R.lanes ∧
      ReverseU.Image e C.flush t ubase (2^H) (Nat.two_pow_pos H) R.lanes := by
  obtain ⟨t,k,E,V,K,frame,B⟩ := refresh A R I text
  exact ⟨t,k,E,V,K,frame,B,ReverseU.empty t ubase _ _⟩

end WMI.PivotCache.CrossBlock

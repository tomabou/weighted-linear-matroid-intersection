import WMI.PivotField
import WMI.PackedAffine

/-!
# Applying a resident packed rectangle of corrections

The selected rows may be in chronological order, and the target block can
come from either orientation. Multiplication uses the active k factors;
it does not depend on future exchanges. The patch kernel includes producing
its affine gate stream. It consumes one resident product slab and one
resident baseline slab, avoiding all per-lane scalar packing here.
-/
namespace WMI.PivotCache.Flush

open WMI.RAM WMI.Packed
open WMI.Packed.Tape WMI.Packed.Emit WMI.Packed.Affine
variable {F : Type} [Field F] {b r n a d m : Nat}
variable (C : Cache F r n)

def rect (is : Fin a → Fin r) (js : Fin d → Fin n) :=
  (C.base.submatrix is js) + (C.left.submatrix is id) * (C.right.submatrix id js)

theorem rect_exact (is : Fin a → Fin r) (js : Fin d → Fin n) :
    rect C is js = C.eval.submatrix is js := by
  ext i j
  simp only [rect, C.product, Matrix.add_apply, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]

def rightRect (is : Fin a → Fin n) (js : Fin d → Fin r) :=
  (C.base.transpose.submatrix is js) + (C.right.transpose.submatrix is id) * (C.left.transpose.submatrix id js)

theorem right_exact (is : Fin a → Fin n) (js : Fin d → Fin r) :
    rightRect C is js = C.eval.transpose.submatrix is js := by
  ext i j
  simp only [rightRect, C.product, Matrix.transpose_apply, Matrix.add_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, id_eq, mul_comm]

def kernel (c : Codec F) := launch c (·+·) (·*·)

/-- Select any live rows/columns in each used lane. There is no requirement
on the unused lanes or any scratch slab. Output is the same chronological
rectangle of the current dictionary, not a post-pivot dictionary. -/
theorem patch (c : Codec F) {s : State b} {pc : Nat}
    (h : Prep s pc false (pair false m).p (pair false m).d m)
    (hl : Layout c (m+m+m) b) (lo : (m+m+m)*c.symbols.length ≤ pc)
    (fit : pc+4*m ≤ 2^b) (text : (kernel c).span < 2^b)
    (pt : Fin b → Fin m → Fin r × Fin n) (used : Fin b → Prop) :
    ∃ t steps, RAM.run (compile (kernel c)) steps (word b 0) s = some t ∧
      steps ≤ 6+m*(32+cost c) ∧
      ∀ l, used l →
        (∀ j, Enc c s (base c b ((pair false m).l j)) l
          (C.base (pt l j).1 (pt l j).2)) →
        (∀ j, Enc c s (base c b ((pair false m).r j)) l
          ((C.left*C.right) (pt l j).1 (pt l j).2)) →
        ∀ j, Enc c t (base c b ((pair false m).out j)) l
          (C.eval (pt l j).1 (pt l j).2) := by
  obtain ⟨t,k,run,cost,result⟩ := generate (pair false m) (·+·) (·*·) c h hl lo fit text
  refine ⟨t,k,run,cost,fun l _ hb hp j => ?_⟩
  rw [C.product, Matrix.add_apply]
  exact result l _ _ hb hp j

/-- A full correctly laid-out patched baseline can drop the active list.
No old terms have to be cleared from the inactive physical cache. -/
theorem commit {q : Nat} {e : F ≃ Fin q} {L : PivotCache.Layout.Region}
    {s t : State b}
    (h : PivotCache.Layout.Image e s L C)
    (hb : ∀ i j, t.mem (word b (L.base i j)) = PivotCache.Word.enc e b (C.eval i j))
    (ht : ∀ x : Word b, L.add ≤ x.val → t.mem x = s.mem x) :
    PivotCache.Layout.Image e t L C.flush := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h.bound.chain
  have slots {x y : F} : PivotCache.Word.address q 0 (e x).val (e y).val < q*q := by
    have hr := Address.digit_lt (e x).isLt (e y).isLt
    simpa [PivotCache.Word.address,Address.digit,Nat.mul_comm (e x).val q] using hr
  have tableFrame (base : Nat) (lo : L.add ≤ base) (hi : base+q*q ≤ 2^b) (x y : F) :
      t.mem (word b (PivotCache.Word.address q base (e x).val (e y).val)) =
      s.mem (word b (PivotCache.Word.address q base (e x).val (e y).val)) := by
    apply ht
    have hh := slots (x := x) (y := y)
    unfold PivotCache.Word.address at hh ⊢
    rw [word_exact (by omega)]
    omega
  refine ⟨h.bound, by simp, ?_, ?_, ?_, ?_, fun i j => ?_, fun i k => ?_, fun j k => ?_⟩
  · intro x y
    have := h.bound.ms
    rw [tableFrame L.mul (by omega) (by omega)]
    exact h.mul x y
  · intro x y
    have := h.bound.am
    rw [tableFrame L.add (by omega) (by omega)]
    exact h.add x y
  · intro x y
    have := h.bound.si
    rw [tableFrame L.sub (by omega) (by omega)]
    exact h.sub x y
  · intro x
    rw [ht]
    · exact h.inverse x
    · have := h.bound.end_
      have := (e x).isLt
      rw [word_exact (by omega)]
      omega
  · rw [hb i j, C.product]
    rfl
  · exact Fin.elim0 k
  · exact Fin.elim0 k

end WMI.PivotCache.Flush

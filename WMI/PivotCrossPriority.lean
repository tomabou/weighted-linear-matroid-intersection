import WMI.PivotCrossRun

/-! # Interface from a frozen Step priority layout to a crossing interval

The priority list may have holes; these are represented as `none`.
The last physical packet used by a shifted slice is a real source
packet, including when it is the extra all-zero guard packet.
-/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed
variable {F : Type} [Field F] {b q r n rows p L before off : ℕ}
  {s : State b} {e : F ≃ Fin q} {C : Cache F r n}
  {lp ls rp rs zp zs native : ℕ}

def embed (order : ℕ → Option (Fin n)) (before off L : ℕ) (j : Fin (p*L)) : Option (Fin n) :=
  order (before*L+off+j.val)

structure PriorityImage (e : F ≃ Fin q) (C : Cache F r n) (s : State b)
    (L lp ls rp rs zp zs native : ℕ) (order : ℕ → Option (Fin n)) : Prop where
  left : ∀ (i : Fin r) (k : Fin C.history.length) (z : Fin b), z.val<L →
    Enc (Image.codec e) s (word b (lp+i.val*ls+k.val*q)) z (C.left i k)
  right : ∀ (k : Fin C.history.length) (j : Fin native) (z : Fin b), z.val<L →
    Enc (Image.codec e) s (word b (rp+k.val*rs+j.val*q)) z
      ((order (j.val*L+z.val)).elim 0 (C.right k))
  base : ∀ (i : Fin r) (j : Fin native) (z : Fin b), z.val<L →
    Enc (Image.codec e) s (word b (zp+i.val*zs+j.val*q)) z
      ((order (j.val*L+z.val)).elim 0 (C.base i))

theorem priority_operands {order : ℕ → Option (Fin n)}
    (im : PriorityImage e C s L lp ls rp rs zp zs native order)
    (R : Fin rows → Fin r) (ids : ℕ → ℕ)
    (index : ∀ i : Fin rows, ids i.val=(R i).val) (bound : before+(p+1)≤native) :
    let S := embed (p:=p) order before off L
    let D := pull R S C
    let RF := fun (i : Fin D.history.length) (j : ℕ) =>
      (order (before*L+j)).elim 0 (C.right (Fin.cast (pull_length R S) i))
    let BF := fun (i : Fin rows) (j : ℕ) => (order (before*L+j)).elim 0 (C.base (R i))
    SourceData e L D s off lp ls (rp+before*q) rs (zp+before*q) zs ids RF BF := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j lane hl
    rw [index,pull_left]
    exact im.left (R i) (Fin.cast (pull_length R _) j) lane hl
  · intro i j lane hl
    let z : Fin native := ⟨before+j.val,by have := j.isLt;omega⟩
    have E := im.right (Fin.cast (pull_length R _) i) z lane hl
    have he : rp+(Fin.cast (pull_length R (embed order before off L)) i).val*rs+z.val*q =
        rp+before*q+id i.val*rs+j.val*q := by
      simp only [Fin.val_cast,id,z,Nat.add_mul]
      omega
    have hc : z.val*L+lane.val=before*L+(j.val*L+lane.val) := by
      simp only [z,Nat.add_mul]
      omega
    rwa [he,hc] at E
  · intro i j lane hl
    let z : Fin native := ⟨before+j.val,by have := j.isLt;omega⟩
    have E := im.base (R i) z lane hl
    have he : zp+(R i).val*zs+z.val*q = zp+before*q+ids i.val*zs+j.val*q := by
      rw [index]
      simp only [z,Nat.add_mul]
      omega
    have hc : z.val*L+lane.val=before*L+(j.val*L+lane.val) := by
      simp only [z,Nat.add_mul]
      omega
    rwa [he,hc] at E
  · intro i j
    rw [pull_right]
    unfold embed
    rw [Nat.add_assoc]
  · intro i j
    change (order (before*L+(off+j.val))).elim 0 (C.base (R i)) =
      (order (before*L+off+j.val)).elim 0 (C.base (R i))
    rw [Nat.add_assoc]

end WMI.PivotCache.CrossBlock


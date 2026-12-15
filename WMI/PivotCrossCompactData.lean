import WMI.PackedSliceMasked
import WMI.PivotCrossPriority

/-! # The terminal block needs no semantic guard in the original compact row -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q r n rows p L valid before off : ℕ}
  {s : State b} {e : F ≃ Fin q} {C : Cache F r n}
  {lp ls rp rs zp zs native : ℕ}

def shortEmbed (order : ℕ → Option (Fin n)) (before off amount L : ℕ)
    (j : Fin ((p+1)*L)) : Option (Fin n) :=
  if j.val<amount then order (before*L+off+j.val) else none

structure CompactData (e : F ≃ Fin q) (L valid : ℕ) (D : Cache F rows ((p+1)*L)) (s : State b)
    (off lp ls rp rs zp zs : ℕ) (ids : ℕ → ℕ)
    (RF : Fin D.history.length → ℕ → F) (BF : Fin rows → ℕ → F) : Prop where
  left : ∀ (i : Fin rows) (j : Fin D.history.length) (lane : Fin b), lane.val<L →
    Enc (Image.codec e) s (word b (lp+ids i.val*ls+j.val*q)) lane (D.left i j)
  right : Slice.PartialSource e s rp rs off L D.history.length (p+1) (p*L+valid) id RF
  base : Slice.PartialSource e s zp zs off L rows (p+1) (p*L+valid) ids BF
  rightIndex : ∀ (i : Fin D.history.length) (j : Fin ((p+1)*L)),
    Slice.zeroAfter off (p*L+valid) RF i (off+j.val)=D.right i j
  baseIndex : ∀ (i : Fin rows) (j : Fin ((p+1)*L)),
    Slice.zeroAfter off (p*L+valid) BF i (off+j.val)=D.base i j

private theorem native_live {a j lane : ℕ}
    (interval : before*L+off+a≤native*L) (hl : j*L+lane<off+a) :
    before+j<native := by
  by_contra! hn
  have hh := Nat.mul_le_mul_right L hn
  rw [Nat.add_mul] at hh
  omega

theorem compact_operands {order : ℕ → Option (Fin n)}
    (im : PriorityImage e C s L lp ls rp rs zp zs native order)
    (R : Fin rows → Fin r) (ids : ℕ → ℕ)
    (index : ∀ i : Fin rows, ids i.val=(R i).val)
    (interval : before*L+off+(p*L+valid)≤native*L) :
    let S := shortEmbed (p:=p) order before off (p*L+valid) L
    let D := pull R S C
    let RF := fun (i : Fin D.history.length) (j : ℕ) =>
      (order (before*L+j)).elim 0 (C.right (Fin.cast (pull_length R S) i))
    let BF := fun (i : Fin rows) (j : ℕ) => (order (before*L+j)).elim 0 (C.base (R i))
    CompactData e L valid D s off lp ls (rp+before*q) rs (zp+before*q) zs ids RF BF := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j lane hl
    rw [index,pull_left]
    exact im.left (R i) (Fin.cast (pull_length R _) j) lane hl
  · intro i j lane hl _ live
    let z : Fin native := ⟨before+j.val,native_live interval live⟩
    have E := im.right (Fin.cast (pull_length R _) i) z lane hl
    have he : rp+(Fin.cast (pull_length R (shortEmbed order before off (p*L+valid) L)) i).val*rs+z.val*q =
        rp+before*q+id i.val*rs+j.val*q := by
      simp only [Fin.val_cast,id,z,Nat.add_mul]
      omega
    have hc : z.val*L+lane.val=before*L+(j.val*L+lane.val) := by simp only [z,Nat.add_mul];omega
    rwa [he,hc] at E
  · intro i j lane hl _ live
    let z : Fin native := ⟨before+j.val,native_live interval live⟩
    have E := im.base (R i) z lane hl
    have he : zp+(R i).val*zs+z.val*q = zp+before*q+ids i.val*zs+j.val*q := by
      rw [index]
      simp only [z,Nat.add_mul]
      omega
    have hc : z.val*L+lane.val=before*L+(j.val*L+lane.val) := by simp only [z,Nat.add_mul];omega
    rwa [he,hc] at E
  · intro i j
    rw [pull_right]
    unfold Slice.zeroAfter shortEmbed
    by_cases h : j.val<p*L+valid
    · have hh : off+j.val<off+(p*L+valid) := by omega
      rw [ite_eq_left hh,ite_eq_left h,Nat.add_assoc]
    · have hh : ¬off+j.val<off+(p*L+valid) := by omega
      rw [ite_eq_right hh,ite_eq_right h]
      rfl
  · intro i j
    change Slice.zeroAfter off (p*L+valid)
      (fun i j => (order (before*L+j)).elim 0 (C.base (R i))) i (off+j.val) =
        (shortEmbed order before off (p*L+valid) L j).elim 0 (C.base (R i))
    unfold Slice.zeroAfter shortEmbed
    by_cases h : j.val<p*L+valid
    · have hh : off+j.val<off+(p*L+valid) := by omega
      rw [ite_eq_left hh,ite_eq_left h,Nat.add_assoc]
    · have hh : ¬off+j.val<off+(p*L+valid) := by omega
      rw [ite_eq_right hh,ite_eq_right h]
      rfl

end WMI.PivotCache.CrossBlock


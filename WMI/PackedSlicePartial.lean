import WMI.PackedSliceEncoded

/-! # Decode only source lanes that belong to the live interval
The second physical packet can overlap unused storage beyond a compact
row. Its contents are only interpreted if the chosen live lane lies there.
-/
namespace WMI.Packed.Slice
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {F : Type} {b q src select ss dst off L h p amount : ℕ}
  {s t : State b} {ids : ℕ → ℕ} {e : F ≃ Fin q}

theorem encoded_select {x y d : ℕ} {value : F} (i : Fin b) (_hi : i.val<L)
    (R : Room b q x y d off L)
    (data : ∀ j<q, t.mem (word b (d+j)) =
      blend (s.mem (word b (x+j))) (s.mem (word b (y+j))) off L)
    (left : ∀ w : Fin b, w.val=off+i.val → i.val<L-off →
      Enc (Image.codec e) s (word b x) w value)
    (right : ∀ w : Fin b, w.val=i.val-(L-off) → L-off ≤ i.val →
      Enc (Image.codec e) s (word b y) w value) :
    Enc (Image.codec e) t (word b d) i value := by
  intro a
  change (t.mem (Bin.eval .add (word b d) (word b (e a).val))).val.testBit i.val=true ↔ _
  rw [wAdd,data _ (e a).isLt,blend_bit _ _ i R.offset R.width]
  by_cases hi' : i.val<L-off
  · rw [ite_eq_left hi']
    let w : Fin b := ⟨off+i.val,by have := R.width;omega⟩
    have h := left w rfl hi' a
    change (s.mem (Bin.eval .add (word b x) (word b (e a).val))).val.testBit w.val=true ↔ a=value at h
    rwa [wAdd] at h
  · rw [ite_eq_right hi']
    let w : Fin b := ⟨i.val-(L-off),(Nat.sub_le _ _).trans_lt i.isLt⟩
    have h := right w rfl (by omega) a
    change (s.mem (Bin.eval .add (word b y) (word b (e a).val))).val.testBit w.val=true ↔ a=value at h
    rwa [wAdd] at h

def PartialSource (e : F ≃ Fin q) (s : State b) (src ss off L h p amount : ℕ)
    (ids : ℕ → ℕ) (f : Fin h → ℕ → F) : Prop :=
  ∀ (i : Fin h) (j : Fin (p+1)) (w : Fin b), w.val<L →
    off≤j.val*L+w.val → j.val*L+w.val<off+amount →
    Enc (Image.codec e) s (word b (src+ids i.val*ss+j.val*q)) w
      (f i (j.val*L+w.val))

def PartialOutput (e : F ≃ Fin q) (s : State b) (dst off L h p amount : ℕ)
    (f : Fin h → ℕ → F) : Prop :=
  ∀ (i : Fin h) (j : Fin p) (lane : Fin b), lane.val<L → j.val*L+lane.val<amount →
    Enc (Image.codec e) s (word b (dst+i.val*(p*q)+j.val*q)) lane
      (f i (off+j.val*L+lane.val))

theorem gather_effect_partial {f : Fin h → ℕ → F}
    (R : GatherRoom b q src select ss dst off L h p ids) (H : PartialSource e s src ss off L h p amount ids f)
    (dat : ∀ i<h, ∀ j<p, ∀ z<q, t.mem (word b (dst+i*(p*q)+j*q+z)) =
        blend (s.mem (word b (src+ids i*ss+j*q+z))) (s.mem (word b (src+ids i*ss+(j+1)*q+z))) off L) :
    PartialOutput e t dst off L h p amount f := by
  intro i j lane hl live
  have hr := R.sourceLow i.val i.isLt
  have hd := R.bound
  have ha := Nat.mul_le_mul_right (p*q) (Nat.succ_le_of_lt i.isLt)
  have hb := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
  have hc := Nat.mul_le_mul_right q (show (j.val+1)+1≤p+1 by have := j.isLt;omega)
  rw [Nat.succ_mul] at ha hb hc
  have M : Room b q (src+ids i.val*ss+j.val*q) (src+ids i.val*ss+(j.val+1)*q)
      (dst+i.val*(p*q)+j.val*q) off L :=
    ⟨by omega,by omega,by omega,R.qFit,R.lanes,R.off⟩
  refine encoded_select lane hl M (fun z hz => dat i.val i.isLt j.val j.isLt z hz) ?_ ?_
  · intro w hw hh
    let a : Fin (p+1) := ⟨j.val,by have := j.isLt;omega⟩
    have hA : a.val*L+w.val=off+j.val*L+lane.val := by change j.val*L+w.val=_;omega
    have hW : w.val<L := by have := R.off;omega
    have H' := H i a w hW (by omega) (by omega)
    rwa [hA] at H'
  · intro w hw hh
    let a : Fin (p+1) := ⟨j.val+1,by have := j.isLt;omega⟩
    have hA : a.val*L+w.val=off+j.val*L+lane.val := by
      change (j.val+1)*L+w.val=_
      rw [Nat.succ_mul]
      have := R.off
      omega
    have H' := H i a w (by omega) (by omega) (by omega)
    rwa [hA] at H'

end WMI.Packed.Slice


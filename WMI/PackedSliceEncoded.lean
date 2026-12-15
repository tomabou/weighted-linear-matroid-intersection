import WMI.PackedSliceGather

/-! # The runtime selector returns the block in locally re-based lanes -/
namespace WMI.Packed.Slice
open WMI.RAM WMI.Packed.Walk WMI.PivotCache
variable {F : Type} {b q src select ss dst off L h p : ℕ}
  {s t : State b} {ids : ℕ → ℕ} {e : F ≃ Fin q}

def Source (e : F ≃ Fin q) (s : State b) (src ss L h p : ℕ) (ids : ℕ → ℕ)
    (f : Fin h → ℕ → F) : Prop :=
  ∀ (i : Fin h) (j : Fin (p+1)) (lane : Fin b), lane.val<L →
    Enc (Image.codec e) s (word b (src+ids i.val*ss+j.val*q)) lane
      (f i (j.val*L+lane.val))

def Output (e : F ≃ Fin q) (s : State b) (dst off L h p : ℕ) (f : Fin h → ℕ → F) : Prop :=
  ∀ (i : Fin h) (j : Fin p) (lane : Fin b), lane.val<L →
    Enc (Image.codec e) s (word b (dst+i.val*(p*q)+j.val*q)) lane
      (f i (off+j.val*L+lane.val))

theorem gather_effect {f : Fin h → ℕ → F}
    (R : GatherRoom b q src select ss dst off L h p ids) (H : Source e s src ss L h p ids f)
    (dat : ∀ i<h, ∀ j<p, ∀ z<q, t.mem (word b (dst+i*(p*q)+j*q+z)) =
        blend (s.mem (word b (src+ids i*ss+j*q+z))) (s.mem (word b (src+ids i*ss+(j+1)*q+z))) off L) :
    Output e t dst off L h p f := by
  intro i j lane hl
  have hr := R.sourceLow i.val i.isLt
  have hd := R.bound
  have ha := Nat.mul_le_mul_right (p*q) (Nat.succ_le_of_lt i.isLt)
  have hb := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
  have hc := Nat.mul_le_mul_right q (show (j.val+1)+1≤p+1 by have := j.isLt; omega)
  rw [Nat.succ_mul] at ha hb hc
  have M : Room b q (src+ids i.val*ss+j.val*q) (src+ids i.val*ss+(j.val+1)*q)
      (dst+i.val*(p*q)+j.val*q) off L :=
    ⟨by omega,by omega,by omega,R.qFit,R.lanes,R.off⟩
  have D (z : ℕ) (hz : z<q) := dat i.val i.isLt j.val j.isLt z hz
  let fx : Fin b → F := fun l => f i (j.val*L+l.val)
  let fy : Fin b → F := fun l => f i ((j.val+1)*L+l.val)
  have H₀ : ∀ l : Fin b, l.val<L →
      Enc (Image.codec e) s (word b (src+ids i.val*ss+j.val*q)) l (fx l) :=
    fun l hl => H i ⟨j.val,by have := j.isLt;omega⟩ l hl
  have H₁ : ∀ l : Fin b, l.val<L →
      Enc (Image.codec e) s (word b (src+ids i.val*ss+(j.val+1)*q)) l (fy l) :=
    fun l hl => H i ⟨j.val+1,by have := j.isLt;omega⟩ l hl
  have E := encoded lane hl M D H₀ H₁
  by_cases hi : lane.val<L-off
  · rw [dite_eq_left hi] at E
    have eq : j.val*L+(off+lane.val)=off+j.val*L+lane.val := by omega
    unfold fx at E
    rwa [eq] at E
  · rw [dite_eq_right hi] at E
    have eq : (j.val+1)*L+(lane.val-(L-off))=off+j.val*L+lane.val := by
      rw [Nat.succ_mul]
      have := R.off
      omega
    unfold fy at E
    rwa [eq] at E

theorem materialize {f : Fin h → ℕ → F}
    (A : GatherArgs s q src select ss dst off L h p)
    (R : GatherRoom b q src select ss dst off L h p ids)
    (I : IndexCopy.Index s select h ids) (H : Source e s src ss L h p ids f) :
    ∃ t, Exec gather s (gatherCost q h p) t ∧
      GatherArgs t q src (select+h) ss (dst+h*(p*q)) off L 0 p ∧
      Gather.Outside s t dst (h*(p*q)) ∧ Output e t dst off L h p f := by
  obtain ⟨t,he,T,fr,dat⟩ := gather_exec A R I
  exact ⟨t,he,T,fr,gather_effect R H dat⟩

end WMI.Packed.Slice


import WMI.GXCompactGrid

/-! # Field-packet refinement into b-bit activation banks -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Compact
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {F : Type} {b q x d k L j a m n i H r w : ℕ}
  {s t v : State b} {e : F ≃ Fin q}

def Full (e : F ≃ Fin q) (s : State b) (p r n : ℕ)
    (hb : 0<b) (X : Fin r → Fin n → F) :=
  ∀ (i : Fin r) (j : Fin n), Enc (Image.codec e) s
    (word b (p+Rows.stride n q b*i.val+j.val/b*q))
    ⟨j.val%b,Nat.mod_lt _ hb⟩ (X i j)

theorem Full.keep {hb : 0<b} {X : Fin r → Fin n → F}
    (I : Full e s d r n hb X)
    (fit : d+r*Rows.stride n q b ≤ 2^b)
    (fr : ∀ z, d ≤ z.val → z.val < d+r*Rows.stride n q b → t.mem z = s.mem z) :
    Full e t d r n hb X := by
  intro i j v
  have hi := Nat.mul_le_mul_right (Rows.stride n q b) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul,Nat.mul_comm i.val] at hi
  have hj := low hb j.isLt (e v).isLt
  have old := I i j v
  unfold hit slot Image.codec at old ⊢
  dsimp only at old ⊢
  rw [wAdd] at old ⊢
  rw [fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
  exact old

theorem short_keep {hb : 2^H ≤ b} {X : Fin r → Fin n → F}
    (I : Planes.FieldImage e s d H r n hb X)
    (fit : d+r*Rows.stride n q (2^H) ≤ 2^b)
    (fr : ∀ z, d ≤ z.val → z.val < d+r*Rows.stride n q (2^H) → t.mem z = s.mem z) :
    Planes.FieldImage e t d H r n hb X := by
  intro i j v
  have hi := Nat.mul_le_mul_right (Rows.stride n q (2^H)) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hi
  have hj := low (Nat.two_pow_pos H) j.isLt (e v).isLt
  have old := I i j v
  unfold hit slot Image.codec Rect.slot Planes.Z at old ⊢
  dsimp only at old ⊢
  rw [wAdd,Nat.add_mul,Nat.mul_assoc i.val] at old ⊢
  unfold Rows.stride at hi hj fit fr
  rw [fr _ (by rw [word_exact (by omega)];omega) (by rw [word_exact (by omega)];omega)]
  exact old

theorem matrix {X : Fin r → Fin n → F} {hb : 2^H ≤ b}
    (I : Planes.FieldImage e s x H r n hb X)
    (A : Args s x d q (2^H) r n) (B : Bound b x d q (2^H) r n) :
    ∃ t, Exec grid s (ticks r n q (2^H)) t ∧ Gather.Outside s t d (r*Rows.stride n q b+q) ∧
      Full e t d r n ((Nat.two_pow_pos H).trans_le hb) X := by
  obtain ⟨t,ex,fr,data⟩ := grid_exec A B
  refine ⟨_,ex,fr,?_⟩
  intro i j v
  have entry := I i j v
  have got := data i.val i.isLt j.val j.isLt _ (e v).isLt
  unfold hit slot Image.codec at entry ⊢
  dsimp only at entry ⊢
  rw [wAdd,Nat.mul_comm (Rows.stride n q b) i.val]
  unfold read at got
  rw [got]
  unfold Rect.slot Planes.Z at entry
  rw [wAdd,Nat.add_mul,Nat.mul_assoc i.val,←Nat.add_assoc] at entry
  exact entry

end WMI.GX.Net.Physical.Book.Link.Build.Compact

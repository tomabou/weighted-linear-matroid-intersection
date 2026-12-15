import WMI.CostWideLocated

/-! Compact reduced input after physical gather and copy. All objective
words retain the ORIGINAL penalty and signed prefixes. No rank condition
is imposed on either of the two compact matrices. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.TensorPrune WMI.Cost.Trace WMI.Cost.Wide
noncomputable section

variable {F : Type} [Field F] {q b r n d : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b} {keep : Finset (Fin n)}
variable {lab : Fin keep.card ≃ Kept keep}

structure Prepared (s : State b) (e : F → Fin q) (a : Problem F r n) (d : ℕ)
    (lab : Fin keep.card ≃ Kept keep) : Prop where
  h₀ : s.mem (word b 0)=word b r
  h₁ : s.mem (word b 1)=word b keep.card
  objective : ∀ j : Fin keep.card, (s.mem (word b (scratch r keep.card+j.val))).val =
    encodeInt (Prepare.padded a d (.inl (WideImage.label lab j)))
  dummy : ∀ j : Fin r, (s.mem (word b (scratch r keep.card+keep.card+j.val))).val =
    encodeInt (Prepare.padded a d (.inr j))
  left : ∀ (z : Fin r) (j : Fin keep.card), s.mem (word b (Cold.left keep.card+Cold.cell z j)) =
    word b (e (restrict a.left keep z (lab j))).val
  right : ∀ (z : Fin r) (j : Fin keep.card), s.mem (word b (Cold.right r keep.card+Cold.cell z j)) =
    word b (e (restrict a.right keep z (lab j))).val

def unrank (lab : Fin keep.card ≃ Kept keep) (j : ℕ) :=
  if h : j<keep.card then (WideImage.label lab ⟨j,h⟩).val else n+(j-keep.card)

def item (a : Problem F r n) (d : ℕ) (lab : Fin keep.card ≃ Kept keep) (j : ℕ) :=
  First.datum a d (unrank lab j)

def physical (lab : Fin keep.card ≃ Kept keep) : Kept keep ⊕ Fin r → Fin keep.card ⊕ Fin r :=
  Sum.map lab.symm id

def number (lab : Fin keep.card ≃ Kept keep) (j : Kept keep ⊕ Fin r) : ℕ :=
  Prepare.idx (physical lab j)

def slot (lab : Fin keep.card ≃ Kept keep) (j : (Kept keep ⊕ Fin r) ⊕ Fin r) : ℕ :=
  Boot.idx (Sum.map (physical lab) id j)

theorem number_lt (j : Kept keep ⊕ Fin r) : number lab j<keep.card+r :=
  Link.label_lt (physical lab j)

theorem slot_lt (j : (Kept keep ⊕ Fin r) ⊕ Fin r) : slot lab j<keep.card+2*r :=
  Boot.idx_lt (Sum.map (physical lab) id j)

omit [Field F] in
theorem item_value (j : Kept keep ⊕ Fin r) :
    (item a d lab (number lab j)).x = Prepare.padded a d (Wide.embed keep j) := by
  cases j with
  | inl x =>
    have hx := (lab.symm x).isLt
    unfold item number physical unrank
    change (First.datum a d (if h : (lab.symm x).val<keep.card then
      (WideImage.label lab ⟨(lab.symm x).val,h⟩).val else n+((lab.symm x).val-keep.card))).x=_
    rw [dite_eq_left hx,show (⟨(lab.symm x).val,hx⟩ : Fin keep.card)=lab.symm x from rfl]
    have eq : WideImage.label lab (lab.symm x)=x.val := by simp [WideImage.label]
    rw [eq]
    exact First.datum_value a d (.inl x.val)
  | inr x =>
    unfold item number physical unrank
    change (First.datum a d (if h : keep.card+x.val<keep.card then
      (WideImage.label lab ⟨keep.card+x.val,h⟩).val else n+(keep.card+x.val-keep.card))).x=_
    rw [dite_eq_right (by omega : ¬keep.card+x.val<keep.card),Nat.add_sub_cancel_left]
    exact First.datum_value a d (.inr x)

omit [Field F] in
theorem Prepared.datum_word (D : Prepared s e a d lab) {j : ℕ} (hj : j<keep.card+r) :
    (s.mem (word b (scratch r keep.card+j))).val=encodeInt (item a d lab j).x := by
  by_cases h : j<keep.card
  · have eq : unrank lab j=(WideImage.label lab ⟨j,h⟩).val := by unfold unrank;rw [dite_eq_left h]
    rw [item,eq]
    change _=encodeInt (First.datum a d (Prepare.idx (.inl (WideImage.label lab ⟨j,h⟩) : Fin n ⊕ Fin r))).x
    rw [First.datum_value]
    exact D.objective ⟨j,h⟩
  · have hj' : j-keep.card<r := by omega
    have eq : unrank lab j=n+(j-keep.card) := by unfold unrank;rw [dite_eq_right h]
    rw [item,eq]
    change _=encodeInt (First.datum a d (Prepare.idx (.inr ⟨j-keep.card,hj'⟩ : Fin n ⊕ Fin r))).x
    rw [First.datum_value]
    have hd := D.dummy ⟨j-keep.card,hj'⟩
    rw [show scratch r keep.card+keep.card+(⟨j-keep.card,hj'⟩ : Fin r).val=scratch r keep.card+j by
      change scratch r keep.card+keep.card+(j-keep.card)=_;omega] at hd
    exact hd

omit [Field F] in
theorem Prepared.frame (D : Prepared s e a d lab) (hf : scratch r keep.card+keep.card+r<2^b)
    (h : ∀ z : Word b, z.val<scratch r keep.card+keep.card+r → t.mem z=s.mem z) :
    Prepared t e a d lab := by
  have eq (x : ℕ) (h₀ : x<scratch r keep.card+keep.card+r) :
      t.mem (word b x)=s.mem (word b x) :=
    h _ (by rw [word_exact (h₀.trans hf)];exact h₀)
  refine ⟨(eq 0 (by unfold scratch Cold.right Cold.left;omega)).trans D.h₀,
    (eq 1 (by unfold scratch Cold.right Cold.left;omega)).trans D.h₁,?_,?_,?_,?_⟩
  · intro j;have := j.isLt;rw [eq _ (by omega)];exact D.objective j
  · intro j;have := j.isLt;rw [eq _ (by omega)];exact D.dummy j
  · intro z j;have := cell_lt z j;rw [eq _ (by unfold scratch Cold.right;omega)];exact D.left z j
  · intro z j;have := cell_lt z j;rw [eq _ (by unfold scratch;omega)];exact D.right z j

theorem Prepared.matrices (D : Prepared s e a d lab) (hq : q≤2^b)
    (z : Fin r) (j : (Kept keep ⊕ Fin r) ⊕ Fin r) :
    Boot.view s e (Cold.left keep.card) z (Sum.map (physical lab) id j) =
      (e (GX.pad (GX.pad (restrict a.left keep)) z j)).val ∧
    Boot.view s e (Cold.right r keep.card) z (Sum.map (physical lab) id j) =
      (e (GX.pad (GX.pad (restrict a.right keep)) z j)).val := by
  rcases j with (j|j)|j
  · simp only [Boot.view,Sum.map_inl,physical,GX.pad]
    rw [D.left,D.right]
    simp only [Equiv.apply_symm_apply]
    exact ⟨word_exact ((e _).isLt.trans_le hq),word_exact ((e _).isLt.trans_le hq)⟩
  · simp [Boot.view,physical,GX.pad,Matrix.one_apply]
  · simp [Boot.view,physical,GX.pad,Matrix.one_apply]

end
end WMI.Cost.WideOuter.Reduced


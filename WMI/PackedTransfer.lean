import WMI.PackedPermute
import WMI.PackedEvaluation
import WMI.TensorPadding

/-!
# Corner-padded row-major wires and the generated tensor schedule

All three coordinate changes have emitted gates. The temporary input
slabs are populated from genuine, possibly smaller row-major operands;
the output slab is copied back in row-major order with a known padded
row stride. No zero-filled scratch is assumed.
-/
namespace WMI.Packed.Transfer
open WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Form WMI.Packed.Arena
open WMI.Packed.Apply WMI.Packed.Evaluation WMI.Packed.MatrixTape
variable {F : Type} {m bank q A B C scratch z r h i j k p l w X Y Z : ℕ}

structure Room (m bank q A B C scratch z r h i j k p l w X Y Z : ℕ) : Prop where
  space : Space m bank q A B C scratch z r h
  left : Permute.Room true m X A z p l i k h
  right : Permute.Room true m Y B z l w k j h
  out : Permute.Room false m C Z z 0 0 i j h
  apart : A+(i*k)^h ≤ B
  low : Y+l*w ≤ A

def flat (v : Values F m) (addr : ℕ) (M : Matrix (Fin p) (Fin l) F) : Prop :=
  ∀ x y, At v (addr + (x.val*l+y.val)) (M x y)

variable [CommSemiring F] {enc : F ≃ Fin q} {d : Values F m}

private theorem pad (H : Permute.Room true m X A z p l i k h)
    (M : Matrix (Fin p) (Fin l) F) (hm : flat d X M) (hz : At d z 0) :
    let v := exec (Permute.tape H) d
    Keeps d v A ∧ ∃ x : ℕ → F, Digits.Holds (a:=i) (c:=k) (n:=h)
        (zeroExtend (i^h) (k^h) M) x ∧ Slab v A 1 ((i*k)^h) (fun _ => x) := by
  let M' := zeroExtend (i^h) (k^h) M
  let val := fun x : Permute.Index i k h => M' x.1 x.2
  have read (x : Permute.Index i k h) : At d (Permute.input true X z p l x) (val x) := by
    unfold val M' Permute.input zeroExtend
    simp only [ite_true,Matrix.of_apply]
    by_cases he : x.1.val < p ∧ x.2.val < l
    · rw [ite_eq_left he,dite_eq_left he]
      exact hm ⟨_,he.1⟩ ⟨_,he.2⟩
    · rw [ite_eq_right he,dite_eq_right he]
      exact hz
  obtain ⟨hf,hout⟩ := Permute.effect H d val read hz
  let addr := Digits.addr i k h
  let f := fun u : ℕ => if hu : u < (i*k)^h then val (addr.symm ⟨u,hu⟩) else 0
  refine ⟨fun j hj => hf j (Or.inl hj),f,?_,?_⟩
  · intro x y
    change f (addr (x,y)).val = _
    unfold f
    rw [dite_eq_left (addr (x,y)).isLt,Fin.eta,Equiv.symm_apply_apply]
  · intro a ha u hu
    have he : a = 0 := by omega
    subst a
    simp only [Nat.zero_mul,Nat.add_zero]
    unfold f
    rw [dite_eq_left hu]
    have hout' := hout (addr.symm ⟨u,hu⟩)
    change At _ (A+(addr (addr.symm ⟨u,hu⟩)).val) _ at hout'
    rw [Equiv.apply_symm_apply] at hout'
    exact hout'

private theorem below {e : Values F m} {L : ℕ} (h : Constants d enc bank z)
    (hb : bank+q ≤ L) (hz : z < L) (hf : Keeps d e L) :
    Constants e enc bank z :=
  ⟨fun x hx => hf.at_eq (by omega : bank+x < L) (h.alphabet x hx), hf.at_eq hz h.zero⟩

omit [CommSemiring F] in
private theorem flat_below {e : Values F m} {L : ℕ} {M : Matrix (Fin p) (Fin l) F}
    (hm : flat d X M) (hl : X+p*l ≤ L) (hf : Keeps d e L) : flat e X M := by
  intro x y
  apply hf.at_eq _ (hm x y)
  have hn := Nat.mul_le_mul_right l (Nat.succ_le_of_lt x.isLt)
  rw [Nat.succ_mul] at hn
  omega

variable (H : Room m bank q A B C scratch z r h i j k p l w X Y Z)

def tape (gs : List (Gate m)) :=
  ((Permute.tape H.left ++ Permute.tape H.right) ++ gs) ++ Permute.tape H.out

def records (i j k r h : ℕ) :=
  Permute.total i k h + Permute.total k j h + Producer.budget i j k r h + Permute.total i j h

theorem length {gs : List (Gate m)} (hg : gs.length = Producer.budget i j k r h) :
    (tape H gs).length = records i j k r h := by simp [tape,records,hg,Nat.add_assoc]

theorem effect (R : Recipe F i j k r) (hi : i*k ≤ r) (hj : k*j ≤ r) (hr : 0 < r)
    {gs : List (Gate m)} (g : Producer.Upward R enc H.space 0 h gs)
    (E : Constants d enc bank z)
    (M : Matrix (Fin p) (Fin l) F) (N : Matrix (Fin l) (Fin w) F)
    (ha : flat d X M) (hb : flat d Y N) (row : Fin p) (col : Fin w) :
    At (exec (tape H gs) d) (Z+(row.val*j^h+col.val)) ((M*N) row col) := by
  obtain ⟨hf,x,hx,sx⟩ := pad H.left M ha E.zero
  have E₁ := below E H.space.coeff H.space.zero hf
  obtain ⟨hf',y,hy,sy⟩ := pad H.right N (flat_below hb H.low hf) E₁.zero
  have hAB : A ≤ B := by have := H.apart; omega
  have E₂ := below E₁ (H.space.coeff.trans hAB) (H.space.zero.trans_le hAB) hf'
  have sx' := sx.frame (t:=exec (Permute.tape H.right) (exec (Permute.tape H.left) d))
    (fun t _ ht => hf' t (by have := H.apart; rw [one_mul] at ht; omega))
  obtain ⟨E₃,prod⟩ := upward_correct R enc hi hj hr g E₂ x y sx' sy
  let M' := zeroExtend (i^h) (k^h) M
  let N' := zeroExtend (k^h) (j^h) N
  let data := exec gs (exec (Permute.tape H.right) (exec (Permute.tape H.left) d))
  let val := fun t : Permute.Index i j h => (M'*N') t.1 t.2
  have hv (t : Permute.Index i j h) :
      At data (Permute.input false C z 0 0 t) (val t) := by
    change At _ (C+(Digits.addr i j h t).val) ((M'*N') t.1 t.2)
    rw [← Digits.complete R hr hx hy t.1 t.2]
    simpa only [Nat.zero_mul,Nat.add_zero] using
      prod 0 (by simp) _ (Digits.addr i j h t).isLt
  have hout := (Permute.effect H.out data val hv E₃.zero).2
    (Fin.castLE H.left.row row,Fin.castLE H.right.col col)
  change At _ (Z+(row.val*j^h+col.val)) ((M'*N') (Fin.castLE H.left.row row)
    (Fin.castLE H.right.col col)) at hout
  unfold M' N' at hout
  rw [zeroExtend_product M N H.left.row H.left.col H.right.col] at hout
  simpa only [data,tape,Form.exec,Tape.eval,List.foldl_append] using hout

end WMI.Packed.Transfer

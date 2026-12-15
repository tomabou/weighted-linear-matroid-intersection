import WMI.PackedProducer

/-! # Correctness of the generated recursive gate tape -/
namespace WMI.Packed.Evaluation
open WMI.RAM WMI.Packed.Tape WMI.Packed.Form WMI.Packed.Tensor
open WMI.Packed.Arena WMI.Packed.Apply WMI.Packed.Round WMI.Packed.Producer

variable {F : Type} [CommSemiring F] {m bank A B C scratch z0 h r i j k q : ℕ}
variable (R : Recipe F i j k r) (enc : F ≃ Fin q)

structure Constants (v : Values F m) (enc : F ≃ Fin q) (bank z0 : ℕ) : Prop where
  alphabet : ∀ c < q, At v (bank+c) (Coeff.decode enc c)
  zero : At v z0 0

omit [CommSemiring F] in
private theorem moveAt {v w : Values F m} {x : F} {p : ℕ}
    (H : At v p x) (hf : ∀ j : Fin m, j.val = p → w j = v j) : At w p x :=
  fun j hj => (hf j hj).trans (H j hj)

private theorem keepConstants {v w : Values F m} (E : Constants v enc bank z0)
    {edge : ℕ} (hb : bank+q ≤ edge) (hz : z0 < edge)
    (hf : ∀ j : Fin m, j.val < edge → w j = v j) :
    Constants w enc bank z0 :=
  ⟨fun c hc => moveAt (E.alphabet c hc) (fun j hj => hf j (by omega)),
    moveAt E.zero (fun j hj => hf j (by omega))⟩

omit [CommSemiring F] in
private theorem slab_read {v : Values F m} {x : ℕ → ℕ → F} {addr N a w : ℕ}
    (h : Slab v addr N (a*w) x) {j k : ℕ} (hj : j<N) (hk : k<a) (z : Fin w) :
    At v (addr+j*(a*w)+k*w+z.val) (x j (k*w+z.val)) := by
  rw [Nat.add_assoc (addr+j*(a*w))]
  apply h j hj
  have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at this
  have := z.isLt
  omega

theorem down_height {d e : ℕ} {gs : List (Gate m)}
    (tt : Downward R enc bank A B C scratch z0 h d e gs) : d+e=h := by
  induction tt <;> omega

theorem up_height {d e : ℕ} {gs : List (Gate m)} {hs : Space m bank q A B C scratch z0 r h}
    (tt : Upward R enc hs d e gs) : d+e=h := by
  induction tt <;> omega

private theorem extent {d e w : ℕ} (hd : d+e≤h) (hw : w≤r) (hr : 0<r) :
    r^d*w^e ≤ r^h := by
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw e)).trans (by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hr hd)

private theorem cap {d e w : ℕ} (hd : d+e≤h) (hw : w≤r) (hr : 0<r) (base : ℕ) :
    base+d*r^h+r^d*w^e ≤ base+(h+1)*r^h := by
  have hp := extent hd hw hr
  rw [Nat.succ_mul]
  have hm := Nat.mul_le_mul_right (r^h) (show d≤h by omega)
  omega

private theorem execute_append (gs ts : List (Gate m)) (v : Values F m) :
    exec (gs++ts) v = exec ts (exec gs v) := by simp [exec,eval]

theorem downward_correct {d e : ℕ} {gs : List (Gate m)} {v : Values F m}
    (hs : Space m bank q A B C scratch z0 r h) (hi : i*k ≤ r) (hj : k*j ≤ r) (hr : 0<r)
    (tt : Downward R enc bank A B C scratch z0 h d e gs)
    (E : Constants v enc bank z0) (a b : ℕ → F)
    (ha : Slab v A 1 ((i*k)^h) (fun _ => a)) (hb : Slab v B 1 ((k*j)^h) (fun _ => b)) :
    Constants (exec gs v) enc bank z0 ∧
    Slab (exec gs v) (A+d*r^h) (r^d) ((i*k)^e) (fun j => (Digits.descend R hr h a b d j).1) ∧
    Slab (exec gs v) (B+d*r^h) (r^d) ((k*j)^e) (fun j => (Digits.descend R hr h a b d j).2) := by
  have hAB := hs.left
  have hBC := hs.right
  have hCS := hs.out
  have hConsts := hs.coeff
  have hz := hs.zero
  induction tt with
  | start => simpa [exec,eval,Digits.descend] using (show Constants v enc bank z0 ∧ _ ∧ _ from ⟨E,ha,hb⟩)
  | @step d e old left right tail hLeft hRight ih =>
    obtain ⟨Ez,Lz,Rz⟩ := ih
    rw [execute_append,execute_append]
    have hh := down_height R enc tail
    have lo := hLeft (exec old v) (Coeff.decode enc)
      (fun x y u => (Digits.descend R hr h a b d x).1 (y*(i*k)^e+u.val))
      (fun row hm l hl => Ez.alphabet l (coeff_bound R enc .left row hm l hl))
      (by
        intro x hx y hy u
        have P : Slab (exec old v) (A+d*r^h) (r^d) ((i*k)*(i*k)^e)
            (fun j => (Digits.descend R hr h a b d j).1) := by rwa [← Nat.pow_succ']
        exact slab_read P hx hy u) Ez.zero
    change Layer.Effect _ _ (Coeff.table enc (Coeff.leftMatrix R)) _ _ (A+(d+1)*r^h) _ _ _ at lo
    have lc := Apply.left R enc hr (fun j => (Digits.descend R hr h a b d j).1) lo
    have ho : h-(d+1)=e := by omega
    have lNew : Slab (exec left (exec old v)) (A+(d+1)*r^h) (r^(d+1)) ((i*k)^e)
        (fun j => (Digits.descend R hr h a b (d+1) j).1) := by
      simpa only [Digits.descend,ho] using lc
    have rNew : Slab (exec left (exec old v)) (B+d*r^h) (r^d) ((k*j)^(e+1))
        (fun j => (Digits.descend R hr h a b d j).2) := by
      refine Rz.frame ?_
      intro z h₀ h₁
      have ht := cap (h:=h) (d:=d) (e:=e+1) (by omega) hj hr B
      have hh' := cap (h:=h) (d:=d+1) (e:=e) (by omega) hi hr A
      apply lo.1 z (by omega)
      right
      rw [Coeff.table_length,← Nat.mul_assoc,← Nat.pow_succ r d]
      change A+(d+1)*r^h+r^(d+1)*(i*k)^e ≤ z.val
      omega
    have Ext : Constants (exec left (exec old v)) enc bank z0 :=
      keepConstants enc Ez hConsts hz fun t ht => lo.1 t (by omega) (Or.inl (by omega))
    have rp := hRight _ (Coeff.decode enc)
      (fun x y u => (Digits.descend R hr h a b d x).2 (y*(k*j)^e+u.val))
      (fun row hm l hl => Ext.alphabet l (coeff_bound R enc .right row hm l hl))
      (by
        intro x hx y hy u
        have P : Slab (exec left (exec old v)) (B+d*r^h) (r^d) ((k*j)*(k*j)^e)
            (fun j => (Digits.descend R hr h a b d j).2) := by rwa [← Nat.pow_succ']
        exact slab_read P hx hy u) Ext.zero
    change Layer.Effect _ _ (Coeff.table enc (Coeff.rightMatrix R)) _ _ (B+(d+1)*r^h) _ _ _ at rp
    have rc := Apply.right R enc hr (fun j => (Digits.descend R hr h a b d j).2) rp
    exact ⟨keepConstants enc Ext hConsts hz fun t ht => rp.1 t (by omega) (Or.inl (by omega)),
      lNew.frame (fun t _ h₁ => by
        have h₂ := cap (h:=h) (d:=d+1) (e:=e) (by omega) hi hr A
        exact rp.1 t (by omega) (Or.inl (by omega))),
      by simpa only [Digits.descend,ho] using rc⟩

theorem upward_correct {d e : ℕ} {gs : List (Gate m)} {v : Values F m}
    {hs : Space m bank q A B C scratch z0 r h} (hi : i*k ≤ r) (hj : k*j ≤ r) (hr : 0<r)
    (tt : Upward R enc hs d e gs)
    (E : Constants v enc bank z0) (a b : ℕ → F)
    (ha : Slab v A 1 ((i*k)^h) (fun _ => a)) (hb : Slab v B 1 ((k*j)^h) (fun _ => b)) :
    Constants (exec gs v) enc bank z0 ∧
    Slab (exec gs v) (C+d*r^h) (r^d) ((i*j)^e) (Digits.ascend R hr h a b e) := by
  have hAB := hs.left
  have hBC := hs.right
  have hCS := hs.out
  have hConsts := hs.coeff
  have hz := hs.zero
  induction tt with
  | @leaf old DD =>
    rw [execute_append]
    obtain ⟨cst,L,Rr⟩ := downward_correct R enc hs hi hj hr DD E a b ha hb
    have L' (x : Fin (r^h)) : At (exec old v) (A+h*r^h+x.val)
        ((Digits.descend R hr h a b h x.val).1 0) := by
      simpa using L x.val x.isLt 0 (by simp)
    have R' (x : Fin (r^h)) : At (exec old v) (B+h*r^h+x.val)
        ((Digits.descend R hr h a b h x.val).2 0) := by
      simpa using Rr x.val x.isLt 0 (by simp)
    obtain ⟨hf,ho⟩ := Leaf.effect (leafFits hs) L' R'
    refine ⟨keepConstants enc cst hConsts hz (fun j hj => hf j (Or.inl (by omega))),?_⟩
    intro x hx y hy
    have hy0 : y=0 := by simpa using hy
    subst y
    simpa [Digits.ascend] using ho ⟨x,hx⟩
  | @step d e old new step hm ih =>
    rw [execute_append]
    obtain ⟨cst,prod⟩ := ih
    let X := Digits.ascend R hr h a b e
    have ph := hm (exec old v) (Coeff.decode enc)
      (fun x y u => if hy : y<r then X (x*r+(⟨y,hy⟩:Fin r).val) u.val else 0)
      (fun row hm l hl => cst.alphabet l (coeff_bound R enc .out row hm l hl))
      (by
        intro x hx y hy u
        change y < r at hy
        rw [dite_eq_left hy]
        have hbound := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hx)
        rw [Nat.succ_mul,show r^d*r=r^(d+1) from (Nat.pow_succ r d).symm] at hbound
        have ht : x*r+y < r^(d+1) := by omega
        have hh := prod (x*r+y) ht u.val u.isLt
        change At (exec old v) (C+(d+1)*r^h+x*(r*((i*j)^e))+y*((i*j)^e)+u.val) _
        rw [← Nat.mul_assoc, Nat.add_assoc (C+(d+1)*r^h),← Nat.add_mul]
        exact hh) cst.zero
    change Layer.Effect _ _ (Coeff.table enc (Coeff.outMatrix R)) _ _ (C+d*r^h) _ _ _ at ph
    exact ⟨keepConstants enc cst hConsts hz (fun j hj => ph.1 j (by omega) (Or.inl (by omega))),
      by simpa only [Digits.ascend] using Apply.out R enc X ph⟩

end WMI.Packed.Evaluation


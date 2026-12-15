import WMI.TensorGaussGuard
import Mathlib.Tactic.Ring

/-! Algebraic specification of one native Gauss–Jordan step; left and
right blocks undergo exactly the same physical row operation. -/
namespace WMI.TensorPrune.Gauss
open Matrix
variable {F : Type} [Field F] {n : ℕ}

def reorder (p k : Fin n) (A : Square F n) : Square F n :=
  A.submatrix (Equiv.swap p k) id

def coeff (A : Square F n) (p : Fin n) (i : Fin n) : F :=
  if i=p then (A p p)⁻¹ else -(A i p*(A p p)⁻¹)

def elimMat (A : Square F n) (p : Fin n) : Square F n :=
  (1 : Square F n).updateCol p (coeff A p)

def step (A B : Square F n) (p : Fin n) : Square F n :=
  Matrix.of fun i j =>
    if i=p then (A p p)⁻¹*B p j else B i j-A i p*((A p p)⁻¹*B p j)

theorem step_eq (A B : Square F n) (p : Fin n) : step A B p=elimMat A p*B := by
  classical
  ext i j
  rw [mul_apply, ←Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  rw [show (elimMat A p) i p = coeff A p i by simp [elimMat]]
  by_cases h : i=p
  · subst i
    have hs : (∑ x ∈ Finset.univ.erase p, elimMat A p p x * B x j)=0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hn := (Finset.mem_erase.mp hx).1
      simp [elimMat,updateCol_ne hn,Matrix.one_apply_ne (Ne.symm hn)]
    rw [hs,add_zero]
    simp [step,coeff]
  · have hs : (∑ x ∈ Finset.univ.erase p, elimMat A p i x * B x j)=B i j := by
      rw [Finset.sum_eq_single i]
      · simp [elimMat,updateCol_ne h]
      · intro x hx hx'
        have hn := (Finset.mem_erase.mp hx).1
        simp [elimMat,updateCol_ne hn,Matrix.one_apply_ne (Ne.symm hx')]
      · intro hx
        exact False.elim (hx (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩))
    rw [hs]
    simp [step,coeff,h]
    ring

theorem elim_det (A : Square F n) (p : Fin n) : (elimMat A p).det=(A p p)⁻¹ := by
  classical
  have hc : (fun k => ∑ i, coeff A p i • (1 : Square F n) k i) = coeff A p := by
    funext k
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hn
      simp [Matrix.one_apply_ne (Ne.symm hn)]
    · simp
  have h := Matrix.det_updateCol_sum (1 : Square F n) p (coeff A p)
  rw [hc] at h
  simpa [elimMat,coeff] using h

theorem step_det (A : Square F n) (p : Fin n) (hp : A p p≠0) (h : A.det≠0) :
    (step A A p).det≠0 := by
  rw [step_eq,Matrix.det_mul,elim_det]
  exact mul_ne_zero (inv_ne_zero hp) h

theorem step_before (A : Square F n) (p : Fin n)
    (hP : identityBefore A p.val) (hp : A p p≠0) :
    identityBefore (step A A p) (p.val+1) := by
  intro i j hj
  by_cases h : j=p
  · subst j
    by_cases hi : i=p
    · subst i
      simp [step, hp]
    · simp [step,hi,hp,Matrix.one_apply_ne hi]
  · have hJ : j.val<p.val := by
      have := fun e : j.val=p.val => h (Fin.ext e)
      omega
    have hn : p≠j := Ne.symm h
    have hz : A p j=0 := by rw [hP p j hJ,Matrix.one_apply_ne hn]
    by_cases hi : i=p
    · subst i
      simp [step,hz,Matrix.one_apply_ne hn]
    · simp [step,hi,hz,hP i j hJ]

theorem reorder_mul (p k : Fin n) (A B : Square F n) :
    reorder p k (A*B)=reorder p k A*B := by
  ext i j
  simp [reorder,Matrix.mul_apply]

theorem reorder_before (A : Square F n) (p k : Fin n) (hk : p.val≤k.val)
    (H : identityBefore A p.val) : identityBefore (reorder p k A) p.val := by
  classical
  intro i j hj
  have hjp : j≠p := by intro h; subst j; omega
  have hjk : j≠k := by intro h; subst j; omega
  rw [show reorder p k A i j = A ((Equiv.swap p k) i) j from rfl,H _ _ hj]
  have fix : Equiv.swap p k j=j := Equiv.swap_apply_of_ne_of_ne hjp hjk
  simp only [Matrix.one_apply]
  have eq : Equiv.swap p k i=j ↔ i=j := by
    constructor
    · intro h
      apply (Equiv.swap p k).injective
      rwa [fix]
    · rintro rfl
      exact fix
  simp [eq]

theorem reorder_det (A : Square F n) (p k : Fin n) (hA : A.det≠0) :
    (reorder p k A).det ≠ 0 := by
  classical
  rw [reorder,Matrix.det_permute]
  refine mul_ne_zero ?_ hA
  by_cases h : p=k
  · subst k
    simp
  · simp [Equiv.Perm.sign_swap h]

structure Good (K A B : Square F n) (p : ℕ) : Prop where
  left : A=B*K
  det : A.det≠0
  cols : identityBefore A p

theorem Good.start (K : Square F n) (h : K.det≠0) : Good K K 1 0 :=
  ⟨(Matrix.one_mul K).symm,h,fun _ _ hn => (Nat.not_lt_zero _ hn).elim⟩

theorem Good.advance {K A B : Square F n} {p k : Fin n}
    (G : Good K A B p.val) (hk : p.val≤k.val) (hn : A k p≠0) :
    let X := reorder p k A
    let Y := reorder p k B
    Good K (step X X p) (step X Y p) (p.val+1) := by
  intro X Y
  have hp : X p p ≠ 0 := by simpa [X,reorder] using hn
  have hXY : X=Y*K := by rw [show X=reorder p k A by rfl,G.left,reorder_mul]
  refine ⟨?_,step_det X p hp (reorder_det A p k G.det),
    step_before X p (reorder_before A p k hk G.cols) hp⟩
  rw [step_eq X X,step_eq X Y,Matrix.mul_assoc,←hXY]

theorem Good.finish {K A B : Square F n} (G : Good K A B n) : B*K=1 := by
  have h : A=1 := Matrix.ext fun i j => G.cols i j j.isLt
  rw [←G.left,h]

end WMI.TensorPrune.Gauss

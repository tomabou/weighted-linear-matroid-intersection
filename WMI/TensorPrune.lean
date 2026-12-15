import WMI.GXCertificate
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Span.Basic

/-! Keeping the weight-ordered column profile of the product columns
preserves exact common-basis optimization. This is an algebraic pruning
theorem; it does not assert the cost of constructing a profile. -/
namespace WMI.TensorPrune

open WMI.GX
open scoped BigOperators

variable {K E : Type} [Field K] [Fintype E] [DecidableEq E] {r : ℕ}

def productColumn (A B : Matrix (Fin r) E K) (e : E) : Fin r × Fin r → K :=
  fun p => A p.1 e * B p.2 e

def ReplacementProfile (A B : Matrix (Fin r) E K) (w : E → Int)
    (keep : Finset E) : Prop :=
  ∀ e, e ∉ keep →
    productColumn A B e ∈ Submodule.span K
      (productColumn A B '' {f | f ∈ keep ∧ w e ≤ w f})

private def form (l : (Fin r → K) →ₗ[K] K)
    (h : (Fin r → K) →ₗ[K] K) : ((Fin r × Fin r) → K) →ₗ[K] K where
  toFun Z := l (fun x => h (fun y => Z (x,y)))
  map_add' Z Q := by
    change l (fun x => h (fun y => Z (x,y) + Q (x,y))) = _
    simp only [← Pi.add_def, map_add]
  map_smul' c Z := by
    change l (fun x => h (fun y => c • Z (x,y))) = _
    simp only [← Pi.smul_def, map_smul, RingHom.id_apply]

private lemma form_product (l h : (Fin r → K) →ₗ[K] K) (a b : Fin r → K) :
    form l h (fun p => a p.1 * b p.2) = l a * h b := by
  change l (fun i => h (fun j => a i * b j)) = _
  have e : (fun i => h (fun j => a i * b j)) = h b • a := by
    funext i
    have hf : (fun j => a i * b j) = a i • b := rfl
    rw [hf, map_smul]
    change a i * h b = h b * a i
    exact mul_comm _ _
  rw [e, map_smul]
  exact mul_comm _ _

omit [Field K] [Fintype E] [DecidableEq E] in
private lemma cols_update (A : Matrix (Fin r) E K) (p : Fin r → E) (i : Fin r) (e : E) :
    cols A (Function.update p i e) = (cols A p).updateCol i (fun j => A j e) := by
  ext x y
  by_cases hy : y = i
  · subst y; simp [cols]
  · simp [cols, Matrix.updateCol_ne, hy]

private def replaceForm (A : Matrix (Fin r) E K) (p : Fin r → E)
    (i : Fin r) : (Fin r → K) →ₗ[K] K :=
  (LinearMap.proj i).comp ((cols A p).cramer)

omit [Fintype E] [DecidableEq E] in
private lemma replaceForm_apply (A : Matrix (Fin r) E K) (p : Fin r → E)
    (i : Fin r) (e : E) :
    replaceForm A p i (fun j => A j e) = (cols A (Function.update p i e)).det := by
  rw [cols_update, ← Matrix.cramer_apply]
  rfl

omit [Fintype E] [DecidableEq E] in
theorem ReplacementProfile.exchange {A B : Matrix (Fin r) E K} {w : E → Int}
    {keep : Finset E} (h : ReplacementProfile A B w keep) {p : Fin r → E}
    (hp : CommonBasis A B p) (i : Fin r) (hi : p i ∉ keep) :
    ∃ f ∈ keep, w (p i) ≤ w f ∧ CommonBasis A B (Function.update p i f) := by
  classical
  let ℓ := form (replaceForm A p i) (replaceForm B p i)
  have calcℓ (e : E) : ℓ (productColumn A B e) =
      (cols A (Function.update p i e)).det * (cols B (Function.update p i e)).det := by
    change form (replaceForm A p i) (replaceForm B p i)
      (fun q => A q.1 e * B q.2 e) = _
    rw [form_product _ _ (fun j => A j e) (fun j => B j e), replaceForm_apply, replaceForm_apply]
  have hn : ℓ (productColumn A B (p i)) ≠ 0 := by
    rw [calcℓ, Function.update_eq_self]
    exact mul_ne_zero hp.1 hp.2
  by_contra! no
  have hzero : Submodule.span K (productColumn A B '' {f | f ∈ keep ∧ w (p i) ≤ w f}) ≤
      LinearMap.ker ℓ := by
    rw [Submodule.span_le]
    rintro _ ⟨f, ⟨hf, hw⟩, rfl⟩
    change ℓ (productColumn A B f) = 0
    rw [calcℓ, mul_eq_zero]
    by_contra! hf'
    exact no f hf hw hf'
  exact hn (hzero (h (p i) hi))

def omitted (keep : Finset E) (p : Fin r → E) : Nat :=
  (Finset.univ.filter fun i => p i ∉ keep).card

omit [Fintype E] [DecidableEq E] in
theorem ReplacementProfile.preserve {A B : Matrix (Fin r) E K} {w : E → Int}
    {keep : Finset E} (h : ReplacementProfile A B w keep) (p : Fin r → E)
    (hp : CommonBasis A B p) :
    ∃ q : Fin r → E, (∀ i, q i ∈ keep) ∧ CommonBasis A B q ∧ total w p ≤ total w q := by
  classical
  generalize hm : omitted keep p = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hkeep : ∀ i, p i ∈ keep
    · exact ⟨p, hkeep, hp, le_rfl⟩
    push Not at hkeep
    obtain ⟨i, hi⟩ := hkeep
    obtain ⟨f, hf, hw, hnew⟩ := h.exchange hp i hi
    let p' := Function.update p i f
    have herase : (Finset.univ.filter fun j => p' j ∉ keep) =
        (Finset.univ.filter fun j => p j ∉ keep).erase i := by
      ext j
      by_cases hj : j = i
      · subst j; simp [p', hf]
      · simp [p', hj, Function.update_of_ne]
    have hlt : omitted keep p' < m := by
      rw [← hm, omitted, herase, omitted]
      exact Finset.card_erase_lt_of_mem (by simp [hi])
    obtain ⟨q, hq, hqbas, hqw⟩ := ih (omitted keep p') hlt p' hnew rfl
    refine ⟨q, hq, hqbas, le_trans ?_ hqw⟩
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j; simpa [p'] using hw
    · simp [p', Function.update_of_ne hj]

/-- Restrict the ground set without changing row indices. -/
def restrict (M : Matrix (Fin r) E K) (keep : Finset E) :
    Matrix (Fin r) {e : E // e ∈ keep} K :=
  M.submatrix id Subtype.val

/- A correct result on the retained columns is already a correct result
on the full input, including the infeasible case. -/
omit [Fintype E] [DecidableEq E] in
theorem ReplacementProfile.liftCorrect {A B : Matrix (Fin r) E K} {w : E → Int}
    {keep : Finset E} (h : ReplacementProfile A B w keep)
    {result : Option (Fin r → {e : E // e ∈ keep})}
    (hr : Correct (restrict A keep) (restrict B keep) (w ∘ Subtype.val) result) :
    Correct A B w (result.map fun f => Subtype.val ∘ f) := by
  cases result with
  | none =>
    change ¬ ∃ q, CommonBasis A B q
    rintro ⟨q, hq⟩
    obtain ⟨p, hpkeep, hp, _⟩ := h.preserve q hq
    change ¬ ∃ f, CommonBasis (restrict A keep) (restrict B keep) f at hr
    exact hr ⟨fun i => ⟨p i, hpkeep i⟩, hp⟩
  | some f =>
    change Optimal (restrict A keep) (restrict B keep) (w ∘ Subtype.val) f at hr
    change Optimal A B w (Subtype.val ∘ f)
    refine ⟨hr.1, fun q hq => ?_⟩
    obtain ⟨p, hpkeep, hp, hpw⟩ := h.preserve q hq
    exact hpw.trans (hr.2 (fun i => ⟨p i, hpkeep i⟩) hp)

end WMI.TensorPrune

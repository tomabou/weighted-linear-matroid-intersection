import WMI.Contract
import WMI.Reference
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sum

/-!
# Executable certification of the scalar GF(2) reference

The checker tests the actual final dictionary and prices.
It does not decide optimality by enumerating solutions. If it accepts, the
returned answer is optimal (or the input is infeasible). Proving that the
solver always supplies an accepted certificate remains a separate obligation.
-/
namespace WMI.VerifiedReference

open WMI.GX WMI.Contract

abbrev F₂ := ZMod 2

def bitValue (col i : Nat) : F₂ := if col.testBit i then 1 else 0

def encodeColumn {r n : Nat} (D : Matrix (Fin r) (Fin n) F₂) (j : Fin n) : Nat :=
  (List.ofFn (fun i : Fin r => (D i j).val <<< i.val)).sum

def encodeProblem {r n : Nat} (a : Problem F₂ r n) : Reference.Input :=
  ⟨r, (List.ofFn (encodeColumn a.left)).toArray,
      (List.ofFn (encodeColumn a.right)).toArray, (List.ofFn a.weight).toArray⟩

def labelCode {r n : Nat} : Fin n ⊕ Fin r → Nat
  | .inl i => i.val
  | .inr i => n+i.val

def decodeLabel {r n : Nat} (x : Nat) (h : x<n+r) : Fin n ⊕ Fin r :=
  if t : x<n then .inl ⟨x,t⟩ else .inr ⟨x-n, by omega⟩

def table {r n : Nat} (d : Reference.Dictionary) (b : Fin r → (Fin n ⊕ Fin r)) :
    Matrix (Fin r) (Fin n ⊕ Fin r) F₂ :=
  fun i e =>
    let pos := (d.slot? (labelCode (b i))).getD r
    bitValue (d.col[labelCode e]?.getD 0) pos

/-- The padding itself supplies a right inverse: the checker need not
compute a determinant. -/
theorem dictionaryOfIdentity {r n : Nat} {F : Type} [Field F]
    (D : Matrix (Fin r) (Fin n) F) (b : Fin r → Fin n ⊕ Fin r)
    (A : Matrix (Fin r) (Fin n ⊕ Fin r) F)
    (h : cols (pad D) b * A = pad D) (hb : cols A b = 1) :
    Dictionary (pad D) b A := by
  refine ⟨?_, h, hb⟩
  have hcoord : cols (pad D) b * cols A Sum.inr = (1 : Matrix (Fin r) (Fin r) F) := by
    have hm := Matrix.submatrix_mul (cols (pad D) b) A id id
      (Sum.inr : Fin r → Fin n ⊕ Fin r) Function.bijective_id
    rw [h, Matrix.submatrix_id_id] at hm
    exact hm.symm.trans (pad.initial D).basic
  intro hz
  have hd := congrArg Matrix.det hcoord
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- An accepted output and its theorem. Checker failure is a distinct case. -/
structure Certificate {r n : Nat} (a : Problem F₂ r n) where
  answer : Option (Fin r → Fin n)
  correct : a.correct answer

def dominatesAll {r n : Nat} (A : Matrix (Fin r) (Fin n ⊕ Fin r) F₂)
    (b : Fin r → Fin n ⊕ Fin r) (x : (Fin n ⊕ Fin r) → Int) : Prop :=
  ∀ i e, A i e = 0 ∨ x e ≤ x (b i)
instance {r n : Nat} (A : Matrix (Fin r) (Fin n ⊕ Fin r) F₂)
    (b : Fin r → Fin n ⊕ Fin r) (x : (Fin n ⊕ Fin r) → Int) :
    Decidable (dominatesAll A b x) := by
  unfold dominatesAll
  letI hd : DecidablePred (fun i : Fin r => ∀ e, A i e = 0 ∨ x e ≤ x (b i)) :=
    fun i => Fintype.decidableForallFintype
  exact Fintype.decidableForallFintype

/-- Checks coordinate identities and terminal prices; it may reject. -/
def certify {r n : Nat} (a : Problem F₂ r n) (s : Reference.State) :
    Option (Certificate a) := do
  if hsize : s.a.basis.size = r then
    let j : Fin r → Nat := fun i => s.a.basis[i.val]'(by omega)
    if hlabels : ∀ i : Fin r, j i < n+r then
      let b : Fin r → Fin n ⊕ Fin r := fun i => decodeLabel (j i) (hlabels i)
      let A₀ := table s.a b
      let A₁ := table s.b b
      let x₀ : (Fin n ⊕ Fin r) → Int := fun i => s.px[labelCode i]?.getD 0
      let x₁ : (Fin n ⊕ Fin r) → Int := fun i => s.py[labelCode i]?.getD 0
      let W : Int := (List.ofFn a.weight).foldl (fun z w => max z (Int.ofNat w.natAbs)) 0
      if hW : 0 ≤ W then
        if hw : ∀ i, -W ≤ a.weight i ∧ a.weight i ≤ W then
          let c := penalty a.weight W r
          if hrep₀ : cols (pad a.left) b * A₀ = pad a.left then
            if hrep₁ : cols (pad a.right) b * A₁ = pad a.right then
              if hb₀ : cols A₀ b = 1 then
                if hb₁ : cols A₁ b = 1 then
                  if hd₀ : dominatesAll A₀ b x₀ then
                    if hd₁ : dominatesAll A₁ b x₁ then
                      if hlow : ∀ e, scaled r c e - 1 ≤ x₀ e + x₁ e then
                        if heq : ∀ i, x₀ (b i) + x₁ (b i) = scaled r c (b i) then
                          let t : Terminal (pad a.left) (pad a.right) c b := {
                            A₀, A₁, b₁ := b, σ := Equiv.refl _, slots := fun _ => rfl,
                            x₀, x₁,
                            left := dictionaryOfIdentity a.left b A₀ hrep₀ hb₀,
                            right := dictionaryOfIdentity a.right b A₁ hrep₁ hb₁,
                            dom₀ := fun i e _ h => (hd₀ i e).resolve_left h,
                            dom₁ := fun i e _ h => (hd₁ i e).resolve_left h,
                            lower := hlow, equal := heq }
                          return ⟨WMI.GX.decode b, t.decode hW hw⟩
                        else none
                      else none
                    else none
                  else none
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

def runCertified {r n : Nat} (a : Problem F₂ r n) : Option (Certificate a) :=
  match Reference.runState (encodeProblem a) with
  | .error _ => none
  | .ok s => certify a s

def runChecked {r n : Nat} (a : Problem F₂ r n) :
    Option (Option (Fin r → Fin n)) :=
  (runCertified a).map Certificate.answer

theorem runChecked_sound {r n : Nat} {a : Problem F₂ r n} {ans : Option (Fin r → Fin n)}
    (h : runChecked a = some ans) : a.correct ans := by
  unfold runChecked at h
  cases e : runCertified a with
  | none => simp [e] at h
  | some c =>
    have eqn : c.answer = ans := by simpa [e] using h
    exact eqn ▸ c.correct

end WMI.VerifiedReference

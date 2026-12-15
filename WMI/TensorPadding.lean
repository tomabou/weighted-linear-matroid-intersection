import WMI.PackedMatrix

/-!
# Arbitrary dimensions from power-sized scalar tapes

Shrinking changes only the seed and output projections; every padded input
cell is replaced by a literal zero. In particular no input is evaluated in
an uncharged seed. The multiplication gates and their order are unchanged.
No work bound for *producing* or loading that tape is asserted here.
-/
namespace WMI.Packed.MatrixTape

variable {F : Type} [Semiring F] {p k w m p' k' w' : ℕ}

def zeroExtend (p' k' : ℕ) (A : Matrix (Fin p) (Fin k) F) :
    Matrix (Fin p') (Fin k') F :=
  Matrix.of fun i j =>
    if h : i.val < p ∧ j.val < k then A ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else 0

@[simp] theorem zeroExtend_cast (A : Matrix (Fin p) (Fin k) F)
    (hp : p ≤ p') (hk : k ≤ k') (i : Fin p) (j : Fin k) :
    zeroExtend p' k' A (Fin.castLE hp i) (Fin.castLE hk j) = A i j := by
  simp [zeroExtend, i.isLt, j.isLt]

theorem zeroExtend_product (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin w) F) (hp : p ≤ p') (hk : k ≤ k') (hw : w ≤ w')
    (i : Fin p) (j : Fin w) :
    (zeroExtend p' k' A * zeroExtend k' w' B) (Fin.castLE hp i) (Fin.castLE hw j) =
      (A * B) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hk) (Fin.castLE_injective hk) _ _ ?_ ?_
  · intro t ht
    have h : ¬t.val < k := fun he => ht ⟨⟨t.val, he⟩, rfl⟩
    simp [zeroExtend, h]
  · intro t
    rw [zeroExtend_cast, zeroExtend_cast]

def Input.shrink (p k w : ℕ) : Input F p' k' w' → Input F p k w
  | .blank => .blank
  | .literal a => .literal a
  | .left i h =>
      if e : i.val < p ∧ h.val < k then .left ⟨i.val,e.1⟩ ⟨h.val,e.2⟩ else .literal 0
  | .right h j =>
      if e : h.val < k ∧ j.val < w then .right ⟨h.val,e.1⟩ ⟨j.val,e.2⟩ else .literal 0

theorem Input.shrink_read (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin w) F) (x : Input F p' k' w') :
    Input.read A B (x.shrink p k w) =
      Input.read (zeroExtend p' k' A) (zeroExtend k' w' B) x := by
  cases x with
  | blank => rfl
  | literal => rfl
  | left i h => by_cases h₀ : i.val < p ∧ h.val < k <;>
      simp [Input.read, Input.shrink, zeroExtend, h₀]
  | right h j => by_cases h₀ : h.val < k ∧ j.val < w <;>
      simp [Input.read, Input.shrink, zeroExtend, h₀]

namespace Circuit

variable {C : Circuit F p' k' w' m}

def shrink (C : Circuit F p' k' w' m) (hp : p ≤ p') (k : ℕ) (hw : w ≤ w') :
    Circuit F p k w m :=
  ⟨fun z => (C.seed z).shrink p k w, C.gates,
    fun i j => C.output (Fin.castLE hp i) (Fin.castLE hw j)⟩

theorem shrink_init (C : Circuit F p' k' w' m) (hp : p ≤ p') (hw : w ≤ w')
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin w) F) :
    (C.shrink hp k hw).init A B = C.init (zeroExtend p' k' A) (zeroExtend k' w' B) := by
  funext z
  exact Input.shrink_read A B (C.seed z)

theorem shrink_correct (h : C.Correct) (hp : p ≤ p') (hk : k ≤ k') (hw : w ≤ w') :
    (C.shrink hp k hw).Correct := by
  intro A B i j
  rw [shrink_init]
  exact (h _ _ (Fin.castLE hp i) (Fin.castLE hw j)).trans
    (congrArg some (zeroExtend_product A B hp hk hw i j))

theorem Correct.shrink (h : C.Correct) (hp : p ≤ p') (hk : k ≤ k') (hw : w ≤ w') :
    ∃ D : Circuit F p k w m, D.Correct ∧ D.gates = C.gates :=
  ⟨C.shrink hp k hw, shrink_correct h hp hk hw, rfl⟩

end Circuit
end WMI.Packed.MatrixTape

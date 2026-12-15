import WMI.PackedBuild
import WMI.TensorGrowth

/-!
# Exact tensor recipes as RAM-interpretable arithmetic tapes

For every recursion depth we construct a circuit existence proof using the
operations of WMI.Packed.Build. The actual list of ADD/MUL gates satisfies
the WMI.TensorSeeds.work bound; its inputs are constants or single entries.
This is a tape-size and tape-execution result. It does not charge a uniform
RAM generator for producing the tape from the dimensions.
-/

namespace WMI.Packed.Fast
open WMI.Packed.Build WMI.Packed.Tensor WMI.Packed.Tensor.Recipe
open WMI.Packed.MatrixTape WMI.TensorSeeds

variable {F : Type} [Field F] {i j k r n p w : ℕ}

def fstMat (u : Port p k w → F) : Matrix (Fin p) (Fin k) F :=
  Matrix.of fun i h => u (.inl (i,h))

def sndMat (u : Port p k w → F) : Matrix (Fin k) (Fin w) F :=
  Matrix.of fun h j => u (.inr (h,j))

def cell (M : Matrix (Fin p) (Fin w) F) (z : Cell p w) := M z.1 z.2

variable (R : Recipe F i j k r)

abbrev Inp (i j k n : ℕ) := Port (i^n) (k^n) (j^n)
abbrev Out (i j n : ℕ) := Cell (i^n) (j^n)

def spec (n : ℕ) (u : Inp i j k n → F) : Out i j n → F :=
  cell (R.product n (fstMat u) (sndMat u))

def before (n : ℕ) (l : Fin r) (u : Inp i j k (n+1) → F) :
    Inp i j k n → F :=
  Sum.elim (cell (R.left n l (fstMat u))) (cell (R.right n l (sndMat u)))

def after (n : ℕ) (u : Fin r × Out i j n → F) : Out i j (n+1) → F :=
  cell (R.out n (fun l => Matrix.of fun x y => u (l,(x,y))))

theorem budget_before (n : ℕ) (l : Fin r) :
    Budget (before R n l) (2 * (i*k)^(n+1) + 2 * (j*k)^(n+1)) := by
  have h₁ : Budget
      (fun u : Inp i j k (n+1) → F => cell (R.left n l (fstMat u)))
      (Fintype.card (Cell (i^n) (k^n)) * (Fintype.card (Fin i × Fin k) * 2)) := by
    apply Budget.tab
    intro x
    exact Budget.form (R.a l) (fun t => Sum.inl (tile i n (t.1,x.1), tile k n (t.2,x.2)))
  have h₂ : Budget
      (fun u : Inp i j k (n+1) → F => cell (R.right n l (sndMat u)))
      (Fintype.card (Cell (k^n) (j^n)) * (Fintype.card (Fin k × Fin j) * 2)) := by
    apply Budget.tab
    intro x
    exact Budget.form (R.b l) (fun t => Sum.inr (tile k n (t.1,x.1), tile j n (t.2,x.2)))
  apply (h₁.join h₂).weaken
  simp only [Cell, Fintype.card_prod, Fintype.card_fin, pow_succ, mul_pow]
  exact le_of_eq (by ring)

theorem budget_after (n : ℕ) :
    Budget (after R n) (2 * r * (i*j)^(n+1)) := by
  have h : Budget (after R n)
      (Fintype.card (Out i j (n+1)) * (Fintype.card (Fin r)*2)) := by
    apply Budget.tab
    intro x
    let u := (tile i n).symm x.1
    let v := (tile j n).symm x.2
    exact Budget.form (fun l => R.c l (u.1,v.1)) (fun l => (l,(u.2,v.2)))
  apply h.weaken
  simp only [Out, Cell, Fintype.card_prod, Fintype.card_fin, mul_pow]
  exact le_of_eq (by ring)

theorem budget (n : ℕ) : Budget (spec R n) (work i j k r n) := by
  induction n with
  | zero =>
    let L : Inp i j k 0 := .inl (0, 0)
    let B : Inp i j k 0 := .inr (0, 0)
    have h := (Budget.read (F := F) L).bin (Budget.read B) true
    exact h.output (fun _ => ())
  | succ n ih =>
    have h₁ := Budget.batch
      (fun l u => spec R n (before R n l u)) (fun l => (budget_before R n l).seq ih)
    have h₂ := h₁.seq (budget_after R n)
    rw [work]
    apply h₂.weaken
    rw [Fintype.card_fin]
    exact le_of_eq (by ring)

include R in
theorem circuit [Fintype F] (n : ℕ) :
    ∃ C : Circuit F (i^n) (k^n) (j^n)
        (Fintype.card (F ⊕ Inp i j k n) + work i j k r n),
      C.Correct ∧ C.gates.length ≤ work i j k r n := by
  apply (budget R n).circuit
  intro A B u v
  unfold spec
  rw [R.correct]
  rfl

end WMI.Packed.Fast

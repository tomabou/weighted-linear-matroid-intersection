import WMI.PivotRegisterLedger

/-!
# Lower envelope of the normalized tariffs

Here `paths` is not an arbitrary cost vector. Every tight successful
augmentation terminates with an entering pair, so r such augmentations
pay at least 2r pivots. This is also what pays for at least √r block
charges. These facts let us relate an absolute instruction bound to
the very same round used by the outer dynamic execution.
-/

namespace WMI.Cost.Trace
open Finset
variable {E F : Type} [Field F] {r n : ℕ}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {S : Scale r n}

omit [Field F] in
theorem Tight.enter_positive {w : E → ℤ} {x y : E ⊕ Fin r → ℤ} {s t : E ⊕ Fin r}
    {ins outs : List E} (p : Tight w x y s t ins outs) : 1 ≤ ins.length := by
  cases p <;> simp

theorem Successes.pivots_floor (G : Successes c) : 2*r ≤ G.paths.pivots := by
  have cnt : (∑ i ∈ range r, 1) = r := by simp
  unfold Paths.pivots
  apply Nat.mul_le_mul_left
  refine cnt.symm.le.trans ?_
  apply sum_le_sum
  intro i hi
  have lt := mem_range.mp hi
  change 1 ≤ if h : i<r then (G.enter ⟨i,h⟩).length else 0
  rw [dite_eq_left lt]
  exact (G.tight ⟨i,lt⟩).enter_positive

theorem Successes.complete_floor (G : Successes c) (B : Buffers S G.paths) :
    Real.sqrt r ≤ (B.fullEvents:ℝ) := by
  have raw : 2*r ≤ B.flushes*blockSize r := by
    refine G.pivots_floor.trans ?_
    unfold Buffers.flushes
    rw [sum_mul,← B.split]
    refine sum_le_sum fun i _ => ?_
    have pos : 0<blockSize r := by unfold blockSize;omega
    have h (m : ℕ) : m < m / blockSize r * blockSize r + blockSize r := by
      rw [← Nat.succ_mul]
      exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    rw [add_mul,add_mul,two_mul]
    exact (show B.left i + B.right i ≤ _ by have := h (B.left i);have := h (B.right i);omega)
  have pos := S.rankPos
  have cmp : 2*(r:ℝ) ≤ B.flushes*(blockSize r:ℝ) := by exact_mod_cast raw
  have rate := cmp.trans (mul_le_mul_of_nonneg_left (blockSize_bounds pos).2 (by positivity))
  have eq : Real.sqrt r ≤ (B.flushes:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2*Real.sqrt r)
    linarith only [rate,Real.sq_sqrt (Nat.cast_nonneg r)]
  exact eq.trans (Nat.cast_le.mpr (Nat.le_add_left _ _))

theorem Successes.work_floor (G : Successes c) (S : Scale r n) :
    (r:ℝ) ≤ workEvents S G.paths := by
  have floor : r ≤ G.paths.pivots := by have := G.pivots_floor;omega
  have hm : 0 ≤ S.mass := by
    unfold Scale.mass
    apply sum_nonneg
    intro i _
    unfold Epochs.mass
    exact sum_nonneg fun _ _ => by positivity
  unfold workEvents
  exact (Nat.cast_le.mpr floor).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem Successes.tariff_floor (G : Successes c) (B : Buffers S G.paths) {g : ℝ} (hg : 0≤g) :
    Real.sqrt r*(n+(n:ℝ)*r*g)+r*(n+(n:ℝ)*Real.sqrt r*g) ≤ ledger B g :=
  add_le_add (mul_le_mul_of_nonneg_right (G.complete_floor B) (by positivity))
    (mul_le_mul_of_nonneg_right (G.work_floor S) (by positivity))

end WMI.Cost.Trace

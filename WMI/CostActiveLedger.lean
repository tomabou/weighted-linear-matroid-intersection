import WMI.CostLiveLedger

/-!
# Reinstating dark-prefix receipts is charged once per accepted epoch

A controller may materialize the elided marker/enter/return triples
*after* live doubling, to obtain raw event numbers exactly. The
prefix includes only old singleton roots and no matrix queries. This
module bounds size and pays an O(r) implementation if used; it is not
an implementation of event writes.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Cost Finset
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E]
variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {k : ℕ}

omit [DecidableEq F₀] [DecidableEq F₁] [Fintype E] in
theorem prefix_size (a : Stage c F₀ F₁) (lo : ℕ) :
    ((a.q.past lo).flatMap Frozen.darkTriple).length ≤ 3*r := by
  rw [Frozen.dark_length,Sheet.past]
  exact Nat.mul_le_mul_left _ ((List.length_filterMap_le _ _).trans (by simp))

/-- Clock overhead for one linear visit over the old physical prefix
and its recovered events. Because the register cursor is at most r,
this charge is bounded even if few of the old slots are still roots. -/
def prefixClock (a : Stage c F₀ F₁) (lo : ℕ) :=
  1 + min lo r + ((a.q.past lo).flatMap Frozen.darkTriple).length

omit [DecidableEq F₀] [DecidableEq F₁] [Fintype E] in
theorem prefixClock_le (a : Stage c F₀ F₁) (lo : ℕ) (hr : 0 < r) :
    prefixClock a lo ≤ 5*r := by
  unfold prefixClock
  have h := prefix_size a lo
  have hm := Nat.min_le_right lo r
  omega

private theorem pay_work (S : WMI.Cost.Scale r n) (P : Paths r) (B : Buffers S P)
    {g : ℝ} (hg : 0 ≤ g) :
    (S.epochCount:ℝ)*n ≤ ledger B g := by
  have hp : (0:ℝ) ≤ P.pivots := by positivity
  have hm : 0 ≤ S.mass := by unfold WMI.Cost.Scale.mass Epochs.mass; exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => Real.sqrt_nonneg _))
  have hw : (S.epochCount:ℝ) ≤ workEvents S P := by unfold workEvents; linarith
  have hn : (0:ℝ) ≤ n := by positivity
  have hbase : (n:ℝ) ≤ n+n*Real.sqrt r*g := le_add_of_nonneg_right (by positivity)
  refine (mul_le_mul hw hbase hn (le_trans (by positivity) hw)).trans ?_
  unfold ledger
  exact le_add_of_nonneg_left (by positivity)

/-- A single prefix reconstruction per *accepted* semantic receipt,
irrespective of how many capped trials that accepted run required.
The exact price offsets may thereby be preserved at constant-factor
extra cost. The per-prefix constant is explicit and independent of n. -/
theorem Blocks.pay_linear (u : Blocks a tape out k) {D : Debit c F₀ F₁}
    (hr : 0 < r) (hn : r ≤ n) (hlen : a.q.labels.length ≤ n) (hinit : a.state.deficit = r)
    (P : Paths r) (B : Buffers (u.steps D hr hn hlen hinit).scale P)
    (clock : ℕ → ℕ → ℕ) (C : ℕ)
    (hclock : ∀ i, i < u.size → ∀ j, j < (u.epochs i).length →
      clock i j ≤ 5*C*r)
    {g : ℝ} (hg : 0 ≤ g) :
    ((∑ i ∈ range u.size, ∑ j ∈ range (u.epochs i).length, clock i j : ℕ):ℝ) ≤
      5*C*ledger B g := by
  let steps := u.steps D hr hn hlen hinit
  have hf : 5*C*r ≤ 5*C*n := Nat.mul_le_mul_left _ hn
  have hsum : (∑ i ∈ range u.size, ∑ j ∈ range (u.epochs i).length, clock i j) ≤
      5*C*n*steps.scale.epochCount := by
    calc
      _ ≤ ∑ i ∈ range u.size, ∑ j ∈ range (u.epochs i).length, 5*C*n := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        have hi' := mem_range.mp hi
        have hj' := mem_range.mp hj
        exact (hclock i hi' j hj').trans hf
      _ = 5*C*n*steps.scale.epochCount := by
        rw [WMI.Cost.Scale.epochCount,mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [sum_const,card_range,smul_eq_mul]
        change (u.epochs i).length * (5*C*n) = 5*C*n*(u.replay D hlen i).count
        rw [u.replay_length D hlen (mem_range.mp hi),Nat.mul_comm]
  have hsum' : ((∑ i ∈ range u.size, ∑ j ∈ range (u.epochs i).length, clock i j : ℕ):ℝ) ≤
      5*C*n*(steps.scale.epochCount:ℝ) := by exact_mod_cast hsum
  exact hsum'.trans (by
    rw [mul_assoc,show (n:ℝ)*(steps.scale.epochCount:ℝ) = steps.scale.epochCount*n by ring]
    exact mul_le_mul_of_nonneg_left (pay_work _ _ B hg) (by positivity))

omit [DecidableEq F₀] [DecidableEq F₁] [Fintype E] in
theorem activeClock_le (a : Stage c F₀ F₁) (lo : ℕ) (hr : 0 < r) :
    1+(r-lo)+(a.q.active lo).length ≤ 3*r := by
  have h := a.q.active_bound lo
  omega

/-- A cursor tape can be scanned over [lo,r) once when preparing the
accepted epoch's active list. The count is bounded by the full-step
ledger rather than a second multiplicative factor from the trials.
A scan *during every trial* needs a separate implementation proof. -/
theorem Blocks.pay_active (u : Blocks a tape out k) {D : Debit c F₀ F₁}
    (hr : 0 < r) (hn : r ≤ n) (hlen : a.q.labels.length ≤ n) (hinit : a.state.deficit = r)
    (P : Paths r) (B : Buffers (u.steps D hr hn hlen hinit).scale P)
    (cursor : ℕ → ℕ → ℕ) (clock : ℕ → ℕ → ℕ) (C : ℕ)
    (hclock : ∀ i (_hi : i < u.size) j (hj : j < (u.epochs i).length),
      clock i j ≤ C * (1+(r-cursor i j)+((u.epochs i)[j].1.q.active (cursor i j)).length))
    {g : ℝ} (hg : 0 ≤ g) :
    ((∑ i ∈ range u.size, ∑ j ∈ range (u.epochs i).length, clock i j : ℕ):ℝ) ≤
      5*C*ledger B g := by
  apply u.pay_linear hr hn hlen hinit P B clock C _ hg
  intro i hi j hj
  have he := activeClock_le (u.epochs i)[j].1 (cursor i j) hr
  calc
    _ ≤ C * (1+(r-cursor i j)+((u.epochs i)[j].1.q.active (cursor i j)).length) := hclock i hi j hj
    _ ≤ C * (3*r) := Nat.mul_le_mul_left _ he
    _ ≤ 5*C*r := by nlinarith

end
end WMI.GX.Net.Priority.Stage


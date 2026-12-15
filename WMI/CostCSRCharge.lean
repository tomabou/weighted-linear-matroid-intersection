import WMI.CostPriorityWidth
import WMI.SearchCSRBridge

/-!
# Paying the physical scalar CSR driver on checked materialized rows

The fee for each actual first entry is linear in the corresponding
row width. The full per-step rank/label inventory pays those fees once,
not on every trial. This only charges CSR scans *after* the row image
is built; it does not implement or account for its construction.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Cost Finset
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E]
variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {k : ℕ}

theorem Blocks.csr_bound (u : Blocks a tape out k) (D : Debit c F₀ F₁)
    (hr : 0 < r) (hn : r ≤ n) (hlen : a.q.labels.length = n) {i j : ℕ}
    (hi : i < u.size) (hj : j < (u.epochs i).length) :
    let z := (u.epochs i)[j]
    let e := (u.replay D hlen.le i).entry j
    ∀ lo, z.1.liveEntry lo = e → z.1.q.Cursor lo →
      z.1.dispatch = some z.2 →
      z.1.csrCost lo ≤ 2300*n+7*n*quantity false e.tape+7*r*quantity true e.tape := by
  intro z e lo he hc ht
  obtain ⟨_,_,ans⟩ := z.1.live_total hr hc ht
  have hlabels : z.1.q.labels.length = n := by
    have eq := u.receiptLabels i hi z (List.getElem_mem hj)
    rw [eq,hlen]
  have h₁ := z.1.receipt_size ht hr
  rw [hlabels, eventMax, ans, List.length_append, he] at h₁
  have h₂ : (answer e.tape).length ≤ 16*n := by omega
  unfold csrCost
  rw [he,hlabels]
  dsimp only
  have hN : 1 ≤ n := hr.trans_le hn
  have hlo : r-lo ≤ r := Nat.sub_le _ _
  omega

theorem Blocks.csr_cost_sum (u : Blocks a tape out k) (D : Debit c F₀ F₁)
    (hr : 0 < r) (hn : r ≤ n) (hlen : a.q.labels.length = n) (hinit : a.state.deficit = r)
    (P : Paths r) (B : Buffers (u.steps D hr hn hlen.le hinit).scale P)
    (clock : ℕ → ℕ → ℕ)
    (hclock : ∀ i (_hi : i < u.size) j (hj : j < (u.epochs i).length),
      ∃ lo, let z := (u.epochs i)[j]
        z.1.liveEntry lo = (u.replay D hlen.le i).entry j ∧ z.1.q.Cursor lo ∧
          z.1.dispatch = some z.2 ∧ clock i j ≤ z.1.csrCost lo)
    {g : ℝ} (hg : 1 ≤ g) :
    ((∑ i ∈ range u.size, ∑ j ∈ range (u.epochs i).length, clock i j : ℕ):ℝ) ≤
      2307*ledger B g := by
  let S := (u.steps D hr hn hlen.le hinit).scale
  have hk (i : ℕ) (hi : i < u.size) :
      (∑ j ∈ range (u.epochs i).length, clock i j) ≤
        2300*n*(u.replay D hlen.le i).count + 14*n*r := by
    let R := u.replay D hlen.le i
    have hl : R.count = (u.epochs i).length := u.replay_length D hlen.le hi
    calc
      _ ≤ ∑ j ∈ range (u.epochs i).length,
          (2300*n+7*n*quantity false (R.entry j).tape+7*r*quantity true (R.entry j).tape) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        obtain ⟨lo,he,hc,ht,hm⟩ := hclock i hi j hj'
        exact hm.trans (u.csr_bound D hr hn hlen hi hj' lo he hc ht)
      _ = 2300*n*R.count +
          (7*n*(∑ j ∈ range R.count, quantity false (R.entry j).tape) +
           7*r*(∑ j ∈ range R.count, quantity true (R.entry j).tape)) := by
        rw [←hl,sum_add_distrib,sum_add_distrib]
        have h₀ : (∑ _j ∈ range R.count, 2300*n) = 2300*n*R.count := by
          rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm]
        have h₁ := mul_sum (s:=range R.count) (f:=fun j => quantity false (R.entry j).tape)
          (a:=7*n)
        have h₂ := mul_sum (s:=range R.count) (f:=fun j => quantity true (R.entry j).tape)
          (a:=7*r)
        rw [h₀,←h₁,←h₂,Nat.add_assoc]
      _ ≤ _ := by
        have h₁ := Nat.mul_le_mul_left (7*n) R.left
        have h₂ := Nat.mul_le_mul_left (7*r) R.right
        dsimp only [R] at *
        nlinarith
  have hi : (∑ i ∈ range u.size, ∑ j ∈ range (u.epochs i).length, clock i j) ≤
      2300*n*S.epochCount + 14*n*r*S.steps := by
    refine (sum_le_sum (fun i hi => hk i (mem_range.mp hi))).trans ?_
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,smul_eq_mul]
    have hstep : S.steps = u.size := rfl
    rw [← hstep, Nat.mul_comm S.steps]
    rfl
  have hi' : ((∑ i ∈ range u.size, ∑ j ∈ range (u.epochs i).length, clock i j : ℕ):ℝ) ≤
      2300*n*(S.epochCount:ℝ) + 14*n*r*S.steps := by exact_mod_cast hi
  have hm : 0 ≤ S.mass := by unfold WMI.Cost.Scale.mass Epochs.mass;exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have hbase : (S.epochCount:ℝ) ≤ workEvents S P := by
    unfold workEvents
    linarith [show 0 ≤ (P.pivots:ℝ) by positivity]
  have hp : (S.epochCount:ℝ)*n ≤ workEvents S P*((n:ℝ)+n*Real.sqrt r*g) :=
    mul_le_mul hbase (le_add_of_nonneg_right (by positivity)) (by positivity) (by linarith)
  have hs : 2*(S.steps:ℝ) ≤ B.fullEvents := by
    unfold Buffers.fullEvents
    push_cast
    linarith [show (0:ℝ) ≤ B.flushes by positivity]
  have hscale : (n:ℝ)*r ≤ n+n*r*g := by
    have hh := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (n:ℝ)*r)
    linarith [show (0:ℝ) ≤ n by positivity]
  have he : (2*(S.steps:ℝ))*((n:ℝ)*r) ≤ B.fullEvents*((n:ℝ)+n*r*g) :=
    mul_le_mul hs hscale (by positivity) (by positivity)
  have ht := mul_le_mul_of_nonneg_left hp (by norm_num : 0 ≤ (2300:ℝ))
  have hu := mul_le_mul_of_nonneg_left he (by norm_num : 0 ≤ (7:ℝ))
  have hv : 0 ≤ workEvents S P*((n:ℝ)+n*Real.sqrt r*g) := by
    exact mul_nonneg (le_trans (by positivity) hbase) (by positivity)
  have hW : 0 ≤ (B.fullEvents:ℝ)*((n:ℝ)+n*r*g) := by positivity
  unfold ledger
  linarith

end
end WMI.GX.Net.Priority.Stage


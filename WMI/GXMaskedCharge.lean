import WMI.GXMaskedRows
import WMI.GXMeter

/-!
# Aggregate charge including support construction

As for the unmasked meter, these are clocks for complete row
operations, not the entire static graph implementation. Each assigned
row has one header and one loop, including its possibly short packet.
-/

namespace WMI.GX.Net.Lane.Stream
variable {E K : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E]

def maskedCharge (s : c.At) (vs : List (V E r)) (n b : ℕ) :=
  (leftCalls s vs).length * total r (packets n b) +
    (rightCalls vs).length * total r (packets r b)

theorem double (s : c.At) (vs : List (V E r)) (n b : ℕ) :
    maskedCharge s vs n b ≤ 2*chargeRows s vs n b := by
  have hl := Nat.mul_le_mul_left (leftCalls s vs).length (total_bound r (packets n b))
  have hr := Nat.mul_le_mul_left (rightCalls vs).length (total_bound r (packets r b))
  unfold maskedCharge chargeRows
  linarith

end WMI.GX.Net.Lane.Stream

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.GX.Net.Lane.Stream

variable {E K F₀ F₁ : Type} [Field K] {r n b : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]

def maskedOne (b : ℕ) (z : Receipt c F₀ F₁) :=
  let a := z.1
  let es := z.2.2
  let xe := a.p.editedLeft a.state es a.x
  let ye := a.p.editedRight a.state es a.y
  if es.any (fun e => cost e == .win) then 0 else
    maskedCharge a.state (shortWaves a.state xe ye a.q.labels).1.flatten a.q.labels.length b

def maskedMeter (b : ℕ) (tape : List (Receipt c F₀ F₁)) := (tape.map (maskedOne b)).sum

theorem masked_bound (b : ℕ) (tape : List (Receipt c F₀ F₁)) :
    maskedMeter b tape ≤ 2*meter b tape := by
  induction tape with
  | nil => simp [meter,maskedMeter]
  | cons z tape ih =>
    change maskedOne b z + maskedMeter b tape ≤ 2*(meterOne b z + meter b tape)
    rw [Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    simp only [maskedOne,meterOne]
    split
    · simp
    · exact WMI.GX.Net.Lane.Stream.double _ _ _ _

variable [DecidableEq F₀] [DecidableEq F₁] [Fintype E]
variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)}

theorem Paid.masked_budget {full : out.state.deficit = 0} {q : Statement c n}
    (link : a.Paid tape out full q) (nd : a.q.labels.Nodup) (hb : 0 < b) :
    (maskedMeter b tape:ℝ) ≤ (2*tariff r) * WMI.Cost.ledger q.buffers (1/b) := by
  have h : (maskedMeter b tape:ℝ) ≤ 2*meter b tape := by exact_mod_cast masked_bound b tape
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (link.row_budget nd hb) (by norm_num))

end WMI.GX.Net.Priority.Stage

namespace WMI.GX.Solver
open WMI.Contract WMI.Cost.Trace WMI.GX.Net.Priority WMI.GX.Net.Lane.Stream WMI.Search
variable {F : Type} [Field F] [DecidableEq F] {r n d : ℕ} {a : Problem F r n}

inductive MaskedCount (a : Problem F r n) (d cut b : ℕ) :
    {i : ℕ} → {m : Match a d i} → Chain a d i m → List (List Log) → ℕ → Prop
  | done (m : Match a d 0) : MaskedCount a d cut b (.done m) [] 0
  | step {i : ℕ} {m : Match a d (i+1)} (out : Phase m)
      (tape : List (Phase m × ℕ × List Event)) (full : out.state.deficit = 0)
      (R : Round m) (paid : (boot (round m) cover cut).Paid tape out full (charges R))
      {tail : List (List Log)} {rest : Chain a d i R.finish} {k : ℕ}
      (hr : MaskedCount a d cut b rest tail k) :
      MaskedCount a d cut b (.more R rest) (tape.map (record (m:=m)) :: tail)
        (Stage.maskedMeter b tape+k)

variable {cut b i : ℕ} {m : Match a d i} {tr : Chain a d i m} {logs : List (List Log)}

theorem Billed.masked_count (link : Billed a d cut tr logs) (hb : 0 < b) :
    ∃ k, MaskedCount a d cut b tr logs k ∧ (k:ℝ) ≤ (2*tariff r)*tr.bill 0 b := by
  induction link with
  | done m => exact ⟨0,.done m,by simp [Chain.bill]⟩
  | @step i m out tape full R paid tail rest ih h =>
    obtain ⟨k,hk,lim⟩ := h
    have hnd : (boot (round m) cover cut).q.labels.Nodup := labels_distinct _ _
    have hp := paid.masked_budget hnd hb
    refine ⟨_,.step out tape full R paid hk,?_⟩
    rw [Nat.cast_add,Chain.bill,Real.rpow_zero,mul_add]
    exact add_le_add hp lim

end WMI.GX.Solver

import WMI.GXFrontDispatch
import WMI.GXFrontCharge

/-!
# Combined selection and relaxation charge on one and the same tape

The cost includes compact frontier emission, loop overhead, zero-field
and availability masking, and all packed relax arithmetic. This is a
kernel meter, not a claim that the rest of the controller is free.
-/
namespace WMI.GX.Net.Lane.Stream.Rate
open WMI.GX.Bits.Front.Emit

def selection (r b : ℕ) : Rate := ⟨10,11*planes r+26,unit b⟩

theorem selection_sum {E : Type} {r : ℕ} (n b : ℕ) (ws : List (List (V E r))) :
    (selection r b).total n r b ws.length ws.flatten.length =
      (ws.map fun vs => ticks b (planes r) (packets (2*(n+r)) b) vs.length).sum := by
  induction ws with
  | nil => simp [total]
  | cons vs ws ih =>
    rw [List.map_cons,List.sum_cons,←ih,List.length_cons,List.flatten_cons,List.length_append]
    simp only [selection,total,ticks]
    ring

def combined (r b : ℕ) := (selection r b).factor+2*tariff r

theorem combined_bound (r b : ℕ) :
    combined r b ≤ 3504*(r+2).log2 + 36*(b-1).log2 + 21660 := by
  have := planes_le r
  simp only [combined,selection,factor,unit,tariff]
  omega

end WMI.GX.Net.Lane.Stream.Rate

namespace WMI.GX.Net.Priority.Stage
open WMI.GX.Net.Lane.Stream

variable {E K F₀ F₁ : Type} [Field K] {r n b : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E]
variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)}

def threshold (b : ℕ) (tape : List (Receipt c F₀ F₁)) :=
  frontSum (Rate.selection r b) b tape + maskedMeter b tape

theorem Paid.threshold_budget {full : out.state.deficit = 0} {q : Statement c n}
    (link : a.Paid tape out full q) (nd : a.q.labels.Nodup) (hb : 0 < b) :
    (threshold b tape:ℝ) ≤ Rate.combined r b * WMI.Cost.ledger q.buffers (1/b) := by
  rw [threshold,Nat.cast_add,Rate.combined,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul]
  exact add_le_add (link.front_budget _ nd hb) (link.masked_budget nd hb)

end WMI.GX.Net.Priority.Stage

namespace WMI.GX.Solver
open WMI.Contract WMI.Cost.Trace WMI.GX.Net.Priority WMI.GX.Net.Lane.Stream WMI.Search
variable {F : Type} [Field F] [DecidableEq F] {r n d : ℕ} {a : Problem F r n}

inductive ThresholdCount (a : Problem F r n) (d cut b : ℕ) :
    {i : ℕ} → {m : Match a d i} → Chain a d i m → List (List Log) → ℕ → Prop
  | done (m : Match a d 0) : ThresholdCount a d cut b (.done m) [] 0
  | step {i : ℕ} {m : Match a d (i+1)} (out : Phase m)
      (tape : List (Phase m × ℕ × List Event)) (full : out.state.deficit = 0)
      (R : Round m) (paid : (boot (round m) cover cut).Paid tape out full (charges R))
      {tail : List (List Log)} {rest : Chain a d i R.finish} {k : ℕ}
      (hr : ThresholdCount a d cut b rest tail k) :
      ThresholdCount a d cut b (.more R rest) (tape.map (record (m:=m)) :: tail)
        (Stage.threshold b tape+k)

variable {cut b i : ℕ} {m : Match a d i} {tr : Chain a d i m} {logs : List (List Log)}

theorem Billed.threshold_count (link : Billed a d cut tr logs) (hb : 0 < b) :
    ∃ k, ThresholdCount a d cut b tr logs k ∧ (k:ℝ) ≤ Rate.combined r b*tr.bill 0 b := by
  induction link with
  | done m => exact ⟨0,.done m,by simp [Chain.bill]⟩
  | @step i m out tape full R paid tail rest ih h =>
    obtain ⟨k,hk,lim⟩ := h
    have hnd : (boot (round m) cover cut).q.labels.Nodup := labels_distinct _ _
    have hp := paid.threshold_budget hnd hb
    refine ⟨_,.step out tape full R paid hk,?_⟩
    rw [Nat.cast_add,Chain.bill,Real.rpow_zero,mul_add]
    exact add_le_add hp lim

end WMI.GX.Solver

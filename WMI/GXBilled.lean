import WMI.GXSolver
import WMI.GXInvoice
import WMI.CostLiveLedger

/-!
# Full-width multiscale accounting on the solver's own logs

Each round is a projection of its paid journey. In particular, changing
the final alignment permutation, prices or dictionary before the next
signed bit is not permitted. The bound is for normalized charges, not
for flat RAM instructions.
-/
namespace WMI.GX.Solver
open WMI.Contract WMI.Cost.Trace WMI.GX.Net.Priority WMI.Search
variable {F : Type} [Field F] [DecidableEq F] {r n d : ℕ} {a : Problem F r n}

def charges {i : ℕ} {m : Match a d (i+1)} (R : Round m) :
    Stage.Statement (round m) (n+r) :=
  ⟨R.steps,R.paths,R.aligned,R.buffers⟩

inductive Billed (a : Problem F r n) (d cut : ℕ) :
    {i : ℕ} → {m : Match a d i} → Chain a d i m → List (List Log) → Prop
  | done (m : Match a d 0) : Billed a d cut (.done m) []
  | step {i : ℕ} {m : Match a d (i+1)} (out : Phase m)
      (tape : List (Phase m × ℕ × List Event)) (full : out.state.deficit = 0)
      (R : Round m) (paid : (boot (round m) cover cut).Paid tape out full (charges R))
      {tail : List (List Log)} {rest : Chain a d i R.finish} (hrest : Billed a d cut rest tail) :
      Billed a d cut (.more R rest) (tape.map (record (m:=m)) :: tail)

variable {cut i : ℕ} {m : Match a d i} {logs : List (List Log)}
variable {ans : Option (Fin r → Fin n)}

theorem endpoint {i : ℕ} {m : Match a d (i+1)} {out : Phase m}
    {tape : List (Phase m × ℕ × List Event)} {full : out.state.deficit = 0}
    {R : Round m} (paid : (boot (round m) cover cut).Paid tape out full (charges R)) :
    R.finish = close m out full := by
  have h : R.steps.perfect = out.q.hp.finish full := paid.2.1
  unfold Round.finish close
  rw [h]

theorem Billed.run {tr : Chain a d i m} (bill : Billed a d cut tr logs) :
    Runs a d cut i m logs tr.answer := by
  induction bill with
  | done m => exact .done m
  | step out tape full R paid _ ih =>
    apply Runs.step _ out tape paid.1 full
    rw [←endpoint paid]
    exact ih

theorem Runs.billed (run : Runs a d cut i m logs ans) (hr : 0 < r) :
    ∃ tr : Chain a d i m, Billed a d cut tr logs ∧ tr.answer = ans := by
  induction run with
  | done m => exact ⟨.done m,.done m,rfl⟩
  | @step i m out tape j full tail ans rest ih =>
    obtain ⟨s,hpaid⟩ := j.invoice hr (Nat.le_add_left _ _) Solver.length full (Stage.Debit.canonical hr)
    let R : Round m := ⟨s.steps,s.paths,s.aligned,s.buffers⟩
    have paid : (boot (round m) cover cut).Paid tape out full (charges R) := hpaid
    have hs : ∃ tr : Chain a d i R.finish, Billed a d cut tr tail ∧ tr.answer = ans := by
      rw [endpoint paid]
      exact ih
    obtain ⟨tr,hbill,hans⟩ := hs
    exact ⟨.more R tr,.step out tape full R paid hbill,hans⟩

theorem charge (ha : a.admissible d) (cut : ℕ) :
    ∃ logs, ∃ tr : Chain a d (lengthBits r n d) (start ha),
      Billed a d cut tr logs ∧
      Runs a d cut (lengthBits r n d) (start ha) logs tr.answer ∧
      a.correct tr.answer ∧ logs.length = lengthBits r n d ∧
      (∀ log ∈ logs, log.length ≤ 2*r) ∧
      ∀ η lanes : ℝ, 0 < lanes →
      tr.bill η lanes ≤
        572*((d:ℝ)+3)*WMI.Cost.L r*
          (WMI.Cost.L n*((n:ℝ)*r+WMI.Cost.Aspect.main n r η / lanes)) := by
  obtain ⟨logs,ans,run,hcorrect,len,short⟩ := solve ha cut
  obtain ⟨tr,hbill,rfl⟩ := run.billed ha.1
  exact ⟨logs,tr,hbill,run,hcorrect,len,short,fun η _ h => tr.full_bill ha η h⟩

end WMI.GX.Solver

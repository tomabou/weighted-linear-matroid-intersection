import WMI.GXController
import WMI.CostChain

/-!
# Total semantic solver for the original two-matrix problem

The induction starts from the common padded identity, runs the entire
capped controller for each signed digit of the actual padded weights,
and decodes the last basis. Every epoch keeps the underlying DAG entry,
the accepted cap and the returned events. There is no assumption that
a successful sequence of searches exists.

This is a trace semantics theorem, not a fixed-program Word-RAM bound.
It neither erases dark-root retries for charging purposes nor assumes
a cost certificate for any of the traces.
-/
namespace WMI.GX.Solver
open WMI.Contract WMI.Cost.Trace WMI.GX.Net.Priority WMI.Search

variable {F : Type} [Field F] {r n d : ℕ} {a : Problem F r n}
abbrev Ground (n r : ℕ) := Fin n ⊕ Fin r

def labels (n r : ℕ) : List (Ground n r) :=
  (List.finRange n).map Sum.inl ++ (List.finRange r).map Sum.inr

theorem cover (z : Ground n r) : z ∈ labels n r := by
  cases z <;> simp [labels]

theorem length : (labels n r).length = n + r := by simp [labels]

abbrev Phase {i : ℕ} (m : Match a d (i+1)) :=
  Stage (round m) (Ground n r) (Ground n r)

noncomputable def close {i : ℕ} (m : Match a d (i+1)) (out : Phase m)
    (full : out.state.deficit = 0) : Match a d i := by
  unfold Match
  rw [← round_goal m]
  exact out.q.hp.finish full

abbrev Log := WMI.Cost.Entry × ℕ × List Event

variable [DecidableEq F]

def record {i : ℕ} {m : Match a d (i+1)} (x : Phase m × ℕ × List Event) : Log :=
  (x.1.entry,x.2)

/-- The scale input is linked to the actual preceding output, including
the independently permuted basis slots on both sides. -/
inductive Runs (a : Problem F r n) (d cut : ℕ) :
    (i : ℕ) → Match a d i → List (List Log) → Option (Fin r → Fin n) → Prop
  | done (m : Match a d 0) : Runs a d cut 0 m [] (decode m.b)
  | step {i : ℕ} (m : Match a d (i+1)) (out : Phase m)
      (tape : List (Phase m × ℕ × List Event))
      (h : (boot (round m) cover cut).Journey tape out)
      (full : out.state.deficit = 0) {tail : List (List Log)} {ans : Option (Fin r → Fin n)}
      (rest : Runs a d cut i (close m out full) tail ans) :
      Runs a d cut (i+1) m (tape.map (record (m:=m)) :: tail) ans

variable {cut i : ℕ} {m : Match a d i} {logs : List (List Log)}
variable {ans : Option (Fin r → Fin n)}

theorem Runs.correct (run : Runs a d cut i m logs ans) (ha : a.admissible d) :
    a.correct ans := by
  induction run with
  | done v =>
    let W := (((n+2)^d:ℕ):ℤ)
    have hW : 0 ≤ W := by unfold W; positivity
    have hw (j : Fin n) : -W ≤ a.weight j ∧ a.weight j ≤ W := by
      have := ha.2.2.1 j
      unfold W
      omega
    exact (v.terminal (penalty a.weight W r) (goal_final a d)).decode hW hw
  | step _ _ _ _ _ _ ih => exact ih

theorem Runs.length (run : Runs a d cut i m logs ans) : logs.length = i := by
  induction run with
  | done => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem total (hr : 0 < r) (cut : ℕ) (m : Match a d i) :
    ∃ logs ans, Runs a d cut i m logs ans ∧ ∀ log ∈ logs, log.length ≤ 2*r := by
  induction i with
  | zero => exact ⟨_,_,.done m,by simp⟩
  | succ i ih =>
    obtain ⟨tape,out,h,_,len,full,_⟩ := digit (round m) cover cut hr
    obtain ⟨tail,ans,rest,short⟩ := ih (close m out full)
    refine ⟨_,ans,.step m out tape h full rest,?_⟩
    rw [List.forall_mem_cons,List.length_map]
    exact ⟨len,short⟩

/-- Unconditional existence and correctness of the multiscale
controller traces. The last bound counts logical frozen epochs only. -/
theorem solve (ha : a.admissible d) (cut : ℕ) :
    ∃ logs ans, Runs a d cut (lengthBits r n d) (start ha) logs ans ∧
      a.correct ans ∧ logs.length = lengthBits r n d ∧
      (∀ log ∈ logs, log.length ≤ 2*r) := by
  obtain ⟨logs,ans,run,short⟩ := total ha.1 cut (start ha)
  exact ⟨logs,ans,run,run.correct ha,run.length,short⟩

end WMI.GX.Solver

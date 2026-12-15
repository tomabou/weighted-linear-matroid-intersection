import WMI.CostReceipts
import WMI.GXBuffers
import WMI.CostWide

/-!
# Semantic reduced scales with the same effective cost ledger

The reduced matroids are the actual restrictions to the one retained
set, with old n, W, digit length, and padding. These semantic rounds
use the certified stage controller. Nothing here implements that
controller on a bounded-word machine.
-/
namespace WMI.Cost.Wide.Semantic
open WMI.Contract WMI.TensorPrune WMI.GX.Net.Priority WMI.Cost.Trace
noncomputable section

variable {F : Type} [Field F] [DecidableEq F] {r n d i : ℕ} {a : Problem F r n}
variable {keep : Finset (Fin n)}

abbrev E (keep : Finset (Fin n)) (r : ℕ) := Kept keep ⊕ Fin r

def labels (keep : Finset (Fin n)) (r : ℕ) : List (E keep r) := Finset.univ.toList

theorem label_mem (x : E keep r) : x ∈ labels keep r := by simp [labels]
theorem label_length : (labels keep r).length = keep.card+r := by
  simp [labels,Fintype.card_sum]

def NeedDebit (a : Problem F r n) (keep : Finset (Fin n)) (d : ℕ) : Prop :=
  ∀ {i : ℕ} (m : Current a keep d (i+1)), Nonempty (Stage.Debit (next m) (E keep r) (E keep r))

theorem round (hr : 0 < r) (cut : ℕ) (m : Current a keep d (i+1))
    (D : Stage.Debit (next m) (E keep r) (E keep r)) :
    ∃ tape out, ∃ (full : out.state.deficit = 0), ∃ R : Round m,
      (boot (next m) label_mem cut).Journey tape out ∧
      R.finish.b = (out.q.hp.finish full).b ∧
      (List.ofFn fun i => (R.paths.enter i).length) = pivotCounts tape := by
  obtain ⟨tape,out,j,_,_,full,_⟩ := digit (next m) label_mem cut hr
  obtain ⟨k,⟨u⟩⟩ := j.split
  have hw : r ≤ keep.card+r := by omega
  have hlen : (boot (next m) label_mem cut).q.labels.length ≤ keep.card+r := label_length.le
  have hinit : (boot (next m) label_mem cut).state.deficit = r := (next m).initial_deficit
  let steps := u.steps D hr hw hlen hinit
  obtain ⟨paths,ha,hp⟩ := j.successes hr full
  have hl := u.perfect_same D hr hw hlen hinit
  let R : Round m := ⟨steps,paths,ha.trans hl.symm,j.buffers u steps rfl paths hp⟩
  refine ⟨tape,out,full,R,j,?_,hp⟩
  have hproof {W W' : E keep r → ℤ} (e : W = W')
      (p : WMI.GX.Perfect (WMI.GX.pad (restrict a.left keep)) (WMI.GX.pad (restrict a.right keep)) W') :
      ((congrArg (WMI.GX.Perfect (WMI.GX.pad (restrict a.left keep))
        (WMI.GX.pad (restrict a.right keep))) e).mpr p).b = p.b := by
    cases e
    rfl
  exact (hproof (next_goal m).symm steps.perfect).trans hl

/-- No intermediate perfect matching is selected independently of
the execution that produced it. -/
theorem chain (D : NeedDebit a keep d) (hr : 0 < r) (cut : ℕ) (m : Current a keep d i) :
    Nonempty (Chain a keep d i m) := by
  induction i with
  | zero => exact ⟨.done m⟩
  | succ i ih =>
    obtain ⟨D'⟩ := D m
    obtain ⟨_,_,_,R,_⟩ := round hr cut m D'
    obtain ⟨tail⟩ := ih R.finish
    exact ⟨.more R tail⟩

theorem normalized (D : NeedDebit a keep d) (ha : a.admissible d)
    (profile : ReplacementProfile a.left a.right a.weight keep) (hk : keep.card ≤ r^2)
    (cut : ℕ) (η : ℝ) (hη : η ≤ 1/2) :
    ∃ c : Chain a keep d (lengthBits r n d) (seed keep ha),
      a.correct c.answer ∧ c.bill η ≤ 1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4 := by
  obtain ⟨c⟩ := chain D ha.1 cut (seed keep ha)
  exact ⟨c,c.correct ha profile,c.reduced_bill ha hk hη⟩

end
end WMI.Cost.Wide.Semantic


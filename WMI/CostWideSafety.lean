import WMI.CostBilledSafety

/-!
# The reduced trace also has complete original-width safety

No padding of the retained ground or special promise k≥r. The payment
is on the same chronological reduced stages, and the width/weights use
the original n and polynomial bound.
-/
namespace WMI.Cost.Wide.Semantic
open WMI.RAM WMI.Contract WMI.Cost.Trace WMI.Cost.PriceWidth WMI.TensorPrune
open WMI.GX.Net.Priority WMI.GX.Net.Priority.Stage
noncomputable section

variable {F : Type} [Field F] [DecidableEq F] {r n d cut i : ℕ} {a : Problem F r n}
variable {keep : Finset (Fin n)}

abbrev Phase {i : ℕ} (m : Current a keep d (i+1)) := Stage (next m) (E keep r) (E keep r)

def charges {m : Current a keep d (i+1)} (R : Round m) :
    Stage.Statement (next m) (keep.card+r) :=
  ⟨R.steps,R.paths,R.aligned,R.buffers⟩

inductive SafeReduced (a : Problem F r n) (keep : Finset (Fin n)) (d cut b : ℕ) :
    {i : ℕ} → {m : Current a keep d i} → Chain a keep d i m → Prop where
  | done (m : Current a keep d 0) : SafeReduced a keep d cut b (.done m)
  | step {i : ℕ} {m : Current a keep d (i+1)} {out : Phase m}
      {tape : List (Receipt (next m) (E keep r) (E keep r))}
      {full : out.state.deficit = 0} {R : Round m}
      (paid : (boot (next m) label_mem cut).Paid tape out full (charges R))
      {rest : Chain a keep d i R.finish}
      (h : SafeDigit out tape b) (hs : SafeReduced a keep d cut b rest) :
      SafeReduced a keep d cut b (.more R rest)

def ReducedSmall (m : Current a keep d i) (M : ℕ) :=
  ∀ e, (m.u e).natAbs ≤ M ∧ (m.v e).natAbs ≤ M

omit [DecidableEq F] in
theorem seed_small (ha : a.admissible d) : ReducedSmall (seed keep ha) (envelope r 0) := by
  have aux {w : E keep r → ℤ} (h : w = fun _ => 0)
      (v : GX.Perfect (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep)) (fun _ => 0)) :
      ((congrArg (GX.Perfect (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep))) h).mpr v).u = v.u ∧
      ((congrArg (GX.Perfect (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep))) h).mpr v).v = v.v := by
    cases h
    exact ⟨rfl,rfl⟩
  have hz : goal a d (lengthBits r n d) ∘ embed keep = fun _ => 0 := by rw [goal_initial ha];rfl
  have h := aux hz (GX.Perfect.start (restrict a.left keep) (restrict a.right keep))
  intro e
  rw [show (seed keep ha).u = (GX.Perfect.start (restrict a.left keep) (restrict a.right keep)).u from h.1,
      show (seed keep ha).v = (GX.Perfect.start (restrict a.left keep) (restrict a.right keep)).v from h.2]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

omit [DecidableEq F] in
theorem finish_small {m : Current a keep d (i+1)} {R : Round m} {out : Phase m} {M : ℕ}
    {full : out.state.deficit = 0} (h : out.Small M)
    (he : R.steps.perfect = out.q.hp.finish full) : ReducedSmall R.finish M := by
  have aux {W W' : E keep r → ℤ} (h : W = W')
      (v : GX.Perfect (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep)) W') :
      ((congrArg (GX.Perfect (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep))) h).mpr v).u = v.u ∧
      ((congrArg (GX.Perfect (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep))) h).mpr v).v = v.v := by
    cases h
    exact ⟨rfl,rfl⟩
  have hp := aux (next_goal m).symm R.steps.perfect
  have huv : R.finish.u = R.steps.perfect.u ∧ R.finish.v = R.steps.perfect.v := hp
  rw [he] at huv
  intro e
  rw [huv.1,huv.2]
  exact h (.inl e)

theorem word_chain (m : Current a keep d i) (cut : ℕ) (P : Program) (Q expo l : ℕ)
    (hr : 0 < r) (hn : r ≤ n) (hbits : d+6 ≤ expo) (hi : l+i ≤ lengthBits r n d)
    (hm : ReducedSmall m (envelope r l)) :
    ∃ t : Chain a keep d i m, SafeReduced a keep d cut (wordBits (Cold.factor P Q d expo) n) t := by
  induction i generalizing l with
  | zero => exact ⟨.done m,.done m⟩
  | succ i ih =>
    obtain ⟨tape,out,j,_,_,full,_⟩ := digit (next m) label_mem cut hr
    obtain ⟨s,paid⟩ := j.invoice hr (Nat.le_add_left _ _) label_length full (Debit.canonical hr)
    let R : Round m := ⟨s.steps,s.paths,s.aligned,s.buffers⟩
    have pw : (boot (next m) label_mem cut).Paid tape out full (charges R) := paid
    have hk : keep.card ≤ n := keep.card_le_univ.trans (by simp)
    have hw : (labels keep r).length ≤ n+r := by rw [label_length];omega
    obtain ⟨hf,hs⟩ := safeDigit j P Q hr hn hw hbits (show l+1 ≤ lengthBits r n d by omega)
      (fun e => (hm e).1) (fun e => (hm e).2)
    obtain ⟨tail,ht⟩ := ih R.finish (l+1) (by omega) (finish_small hf pw.2.1)
    exact ⟨.more R tail,.step pw hs ht⟩

theorem word_profile (ha : a.admissible d) (hp : ReplacementProfile a.left a.right a.weight keep)
    (hk : keep.card ≤ r^2) (cut : ℕ) (P : Program) (Q expo : ℕ) (hbits : d+6 ≤ expo)
    (η : ℝ) (hη : η ≤ 1/2) :
    ∃ t : Chain a keep d (lengthBits r n d) (seed keep ha),
      SafeReduced a keep d cut (wordBits (Cold.factor P Q d expo) n) t ∧
      a.correct t.answer ∧ t.bill η ≤ 1144*((d:ℝ)+3)*L r*L n*(r:ℝ)^4 := by
  obtain ⟨t,ht⟩ := word_chain (seed keep ha) cut P Q expo 0 ha.1 ha.2.1 hbits (by omega) (seed_small ha)
  exact ⟨t,ht,t.correct ha hp,t.reduced_bill ha hk hη⟩

end
end WMI.Cost.Wide.Semantic


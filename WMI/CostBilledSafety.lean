import WMI.CostMachineBounds

/-!
# Every digit of a billed original-size execution fits the same RAM

The certificate is indexed by the *same* billed run, not by a collection
of separately chosen matrices or price histories.
-/
namespace WMI.Cost.PriceWidth
open WMI.Contract WMI.Cost.Trace WMI.GX.Solver WMI.GX.Net.Priority WMI.GX.Net.Priority.Stage WMI.RAM
noncomputable section

variable {F : Type} [Field F] [DecidableEq F] {r n d cut i : ℕ} {a : Problem F r n}

inductive SafeBilled (a : Problem F r n) (d cut b : ℕ) :
    {i : ℕ} → {m : Match a d i} → {t : Chain a d i m} → {logs : List (List Log)} →
      Billed a d cut t logs → Prop where
  | done (m : Match a d 0) : SafeBilled a d cut b (.done m)
  | step {i : ℕ} {m : Match a d (i+1)} {out : Phase m}
      {tape : List (Receipt (round m) (Ground n r) (Ground n r))}
      {full : out.state.deficit = 0} {R : Round m}
      {paid : (boot (round m) cover cut).Paid tape out full (charges R)}
      {tail : List (List Log)} {rest : Chain a d i R.finish}
      {hrest : Billed a d cut rest tail}
      (h : SafeDigit out tape b) (hs : SafeBilled a d cut b hrest) :
      SafeBilled a d cut b (.step out tape full R paid hrest)

theorem billed_safety {m : Match a d i} {t : Chain a d i m} {logs : List (List Log)}
    (R : Billed a d cut t logs) (P : Program) (Q expo l : ℕ)
    (hr : 0 < r) (hn : r ≤ n) (hbits : d+6 ≤ expo) (hi : l+i ≤ lengthBits r n d)
    (hm : MatchSmall m (envelope r l)) :
    SafeBilled a d cut (wordBits (Cold.factor P Q d expo) n) R := by
  induction R generalizing l with
  | done m => exact .done m
  | @step i m out tape full RR paid tail rest hrest ih =>
    have hw : (labels n r).length ≤ n+r := (WMI.GX.Solver.length (n:=n) (r:=r)).le
    obtain ⟨hf,hs⟩ := safeDigit paid.1 P Q hr hn hw hbits (show l+1 ≤ lengthBits r n d by omega)
      (fun e => (hm e).1) (fun e => (hm e).2)
    have he : MatchSmall RR.finish (envelope r (l+1)) := (endpoint paid).symm ▸ finish_small hf
    exact .step (paid:=paid) hs (ih (l+1) (by omega) he)

theorem word_billed (ha : a.admissible d) (cut : ℕ) (P : Program) (Q expo : ℕ)
    (hbits : d+6 ≤ expo) :
    ∃ logs, ∃ t : Chain a d (lengthBits r n d) (start ha),
      ∃ R : Billed a d cut t logs,
        SafeBilled a d cut (wordBits (Cold.factor P Q d expo) n) R ∧ a.correct t.answer := by
  obtain ⟨logs,t,R,_,correct,_⟩ := charge ha cut
  exact ⟨logs,t,R,billed_safety R P Q expo 0 ha.1 ha.2.1 hbits (by omega) (init ha),correct⟩

end
end WMI.Cost.PriceWidth


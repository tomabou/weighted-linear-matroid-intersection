import WMI.CostDebit

/-!
# Every replay entry is the actual live search of its original epoch

This is stronger than just matching the total bill. The budgeted entry at
index j comes from that very same raw receipt, with its own cursor. Its
live answer is the raw answer minus only already dark prefix triples.
The raw cap need not equal the live cap.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Cost
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E]

variable {a b out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {cap : ℕ} {es : List Event} {k : ℕ}

theorem Blocks.replay_tape (D : Debit c F₀ F₁) (u : Blocks a tape out k)
    (hlen : a.q.labels.length ≤ n) {i : ℕ} (hi : i < u.size) :
    ∃ xs : List Entry, List.Forall₂ Effective (u.epochs i) xs ∧
      (u.replay D hlen i).count = xs.length ∧
      ∀ j, (u.replay D hlen i).entry j = xs.getD j a.entry := by
  unfold Blocks.replay
  rw [dite_eq_left hi]
  have he := Classical.choose_spec (u.debit D i hi)
  exact ⟨_,he.1,rfl,fun _ => rfl⟩

theorem Blocks.replay_length (D : Debit c F₀ F₁) (u : Blocks a tape out k)
    (hlen : a.q.labels.length ≤ n) {i : ℕ} (hi : i < u.size) :
    (u.replay D hlen i).count = (u.epochs i).length := by
  obtain ⟨xs,hx,hc,hj⟩ := u.replay_tape D hlen hi
  exact hc.trans hx.length_eq.symm

theorem Blocks.replay_receipt (D : Debit c F₀ F₁) (u : Blocks a tape out k)
    (hlen : a.q.labels.length ≤ n) {i j : ℕ} (hi : i < u.size) (hj : j < (u.epochs i).length) :
    Effective (u.epochs i)[j] ((u.replay D hlen i).entry j) := by
  obtain ⟨xs,hx,hc,he⟩ := u.replay_tape D hlen hi
  have hh : j < xs.length := hx.length_eq ▸ hj
  rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
  exact hx.get hj hh

theorem Blocks.replay_win (D : Debit c F₀ F₁) (u : Blocks a tape out k)
    (hr : 0 < r) (hlen : a.q.labels.length ≤ n) {i j : ℕ}
    (hi : i < u.size) (hj : j < (u.epochs i).length) :
    (∃ ev ∈ answer ((u.replay D hlen i).entry j).tape, cost ev = .win) ↔
      ∃ ev ∈ (u.epochs i)[j].2.2, cost ev = .win :=
  (u.replay_receipt D hlen hi hj).win hr

omit [Fintype E] in
theorem Burst.labels (h : Burst a tape b) :
    ∀ z ∈ tape, z.1.q.labels = a.q.labels := by
  induction h with
  | nil => simp
  | cons win _ ih =>
    have hh := win
    obtain ⟨_,_,ps,_,m,_,_,_,_,_,hl,_⟩ := hh
    intro z hz
    rcases List.mem_cons.mp hz with rfl|he
    · rfl
    · exact (ih z he).trans hl

omit [Fintype E] in
theorem Burst.endLabels (h : Burst a tape b) : b.q.labels = a.q.labels := by
  induction h with
  | nil => rfl
  | cons win _ ih =>
    obtain ⟨_,_,ps,_,m,_,_,_,_,_,hl,_⟩ := win
    exact ih.trans hl

theorem Blocks.receiptLabels (u : Blocks a tape out k) (i : ℕ) (hi : i < u.size) :
    ∀ z ∈ u.epochs i, z.1.q.labels = a.q.labels := by
  induction u generalizing i with
  | last w _ =>
    have he : i=0 := by simpa [Blocks.size] using hi
    subst i
    exact w.labels
  | more w miss rest h ih =>
    cases i with
    | zero =>
      intro z hz
      rw [Blocks.epochs] at hz
      rcases List.mem_append.mp hz with h|h
      · exact w.labels _ h
      · obtain rfl := List.mem_singleton.mp h
        exact w.endLabels
    | succ i =>
      intro z hz
      exact (ih i (by simpa only [Blocks.size,Nat.succ_lt_succ_iff] using hi) z hz).trans
        (miss.effects.2.2.trans w.endLabels)

/-- Effective cap and answer are at the actual input width. The match
with an unfiltered semantic receipt includes only the already-debited
dark triples, and therefore preserves path success. -/
theorem Blocks.replay_run (D : Debit c F₀ F₁) (u : Blocks a tape out k)
    (hr : 0 < r) (hlen : a.q.labels.length = n) {i j : ℕ}
    (hi : i < u.size) (hj : j < (u.epochs i).length) :
    let z := (u.epochs i)[j]
    let e := (u.replay D hlen.le i).entry j
    ∃ lo, z.1.q.Cursor lo ∧ z.1.liveEntry lo = e ∧
      z.1.liveDispatch lo = some (e.accepted r n,answer e.tape) ∧
      z.2.2 = (z.1.q.past lo).flatMap Frozen.darkTriple ++ answer e.tape := by
  intro z e
  obtain ⟨lo,hcur,he,hx,hans⟩ := (u.replay_receipt D hlen.le hi hj).run hr
  have hlabel : z.1.q.labels = a.q.labels := u.receiptLabels i hi z (List.getElem_mem hj)
  refine ⟨lo,hcur,he,?_,hans⟩
  have he' : z.1.q.labels.length = n := (congrArg List.length hlabel).trans hlen
  change z.1.liveDispatch lo = some (e.accepted r z.1.q.labels.length,answer e.tape) at hx
  rw [←he']
  exact hx

end
end WMI.GX.Net.Priority.Stage


import WMI.CostBlocks
import WMI.SearchLive

/-!
# Effective replay ledgers for actual GX steps

The raw journey can contain redundant dark-root triples. A charged entry
uses the *live* suffix evaluator instead, and is tied to a successful
execution of the semantic controller and to its own cursor invariant.
The two nonduplication sums are proved by a separate potential debit.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Cost Finset
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E]

variable {a b out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {cap : ℕ} {es : List Event} {k : ℕ}

def Effective (z : Receipt c F₀ F₁) (e : Entry) : Prop :=
    ∃ lo, z.1.q.Cursor lo ∧ z.1.dispatch = some z.2 ∧ z.1.liveEntry lo = e

omit [DecidableEq F₀] [DecidableEq F₁] [Fintype E] in
theorem Effective.win {z : Receipt c F₀ F₁} {e : Entry} (h : Effective z e) (hr : 0 < r) :
    (∃ ev ∈ answer e.tape, cost ev = .win) ↔ ∃ ev ∈ z.2.2, cost ev = .win := by
  obtain ⟨lo,hc,he,rfl⟩ := h
  exact z.1.live_win hr hc he

omit [DecidableEq F₀] [DecidableEq F₁] [Fintype E] in
theorem Effective.run {z : Receipt c F₀ F₁} {e : Entry} (h : Effective z e) (hr : 0 < r) :
    ∃ lo, z.1.q.Cursor lo ∧ z.1.liveEntry lo = e ∧
      z.1.liveDispatch lo = some (e.accepted r z.1.q.labels.length, answer e.tape) ∧
      z.2.2 = (z.1.q.past lo).flatMap Frozen.darkTriple ++ answer e.tape := by
  obtain ⟨lo,hc,he,rfl⟩ := h
  obtain ⟨ht,_,hap⟩ := z.1.live_total hr hc he
  exact ⟨lo,hc,rfl,ht,hap⟩

def mass (side : Bool) (xs : List Entry) : ℕ :=
  (xs.map fun e => quantity side e.tape).sum

theorem mass_cons (side : Bool) (e : Entry) (xs : List Entry) :
    mass side (e::xs) = quantity side e.tape+mass side xs := rfl

theorem mass_concat (side : Bool) (xs ys : List Entry) :
    mass side (xs++ys) = mass side xs + mass side ys := by simp [mass,List.sum_append]

theorem mass_range (side : Bool) (xs : List Entry) (fallback : Entry) :
    (∑ j ∈ range xs.length, quantity side (xs.getD j fallback).tape) = mass side xs := by
  induction xs with
  | nil => simp [mass]
  | cons e xs ih =>
    rw [List.length_cons, Finset.sum_range_succ',mass_cons]
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih,Nat.add_comm]

/-- An explicit local interface for the pending amortisation argument:
the same potential bounds terminal exhaustion and decreases by the
actual effective search cost at every successful commit. -/
structure Debit (c : Scale D₀ D₁) (F₀ F₁ : Type) [DecidableEq F₀] [DecidableEq F₁] where
  potential : Stage c F₀ F₁ → ℕ → Bool → ℕ
  upper : ∀ a i side, potential a i side ≤ if side then a.q.labels.length else r
  finish : ∀ (a : Stage c F₀ F₁) i, a.q.Cursor i →
    ∀ side, quantity side (a.liveEntry i).tape ≤ potential a i side
  commit : ∀ (a b : Stage c F₀ F₁) cap es (_win : a.Commit b cap es) i, a.q.Cursor i →
    ∃ j, b.q.Cursor j ∧ ∀ side, quantity side (a.liveEntry i).tape + potential b j side ≤ potential a i side

omit [Fintype E] in
theorem Burst.debit (D : Debit c F₀ F₁) (h : Burst a tape b) {i : ℕ} (hi : a.q.Cursor i) :
    ∃ xs j, b.q.Cursor j ∧ List.Forall₂ Effective tape xs ∧
      ∀ side, mass side xs + D.potential b j side ≤ D.potential a i side := by
  induction h generalizing i with
  | nil a => exact ⟨[],i,hi,.nil,fun _ => by simp [mass]⟩
  | @cons a v b cap es tail win rest ih =>
    obtain ⟨j,hj,hd⟩ := D.commit a v cap es win i hi
    obtain ⟨xs,j',hj',hv,hbal⟩ := ih hj
    refine ⟨a.liveEntry i::xs,j',hj',.cons ⟨i,hi,win.1,rfl⟩ hv,?_⟩
    intro side
    rw [mass_cons]
    have h₁ := hd side
    have h₂ := hbal side
    omega

private theorem append₂ {α β : Type} {R : α → β → Prop} {xs ys ss ts}
    (h : List.Forall₂ R xs ys) (h' : List.Forall₂ R ss ts) :
    List.Forall₂ R (xs++ss) (ys++ts) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he ih

theorem Blocks.debit (D : Debit c F₀ F₁) (u : Blocks a tape out k) (i : ℕ) (hi : i < u.size) :
    ∃ xs, List.Forall₂ Effective (u.epochs i) xs ∧
      ∀ side, mass side xs ≤ if side then (u.stateAt i).q.labels.length else r := by
  induction u generalizing i with
  | @last a b wins w done =>
    have he : i=0 := by simpa [Blocks.size] using hi
    subst i
    obtain ⟨xs,j,hj,hv,hbal⟩ := w.debit D a.q.cursor_zero
    refine ⟨xs,hv,?_⟩
    intro side
    rw [Blocks.zero_eq]
    exact (Nat.le_add_right _ _).trans ((hbal side).trans (D.upper a 0 side))
  | @more a b next out wins tail cap es k w miss rest progress ih =>
    cases i with
    | zero =>
      obtain ⟨xs,j,hj,hv,hbal⟩ := w.debit D a.q.cursor_zero
      have hm : Effective ((b,cap,es) : Receipt c F₀ F₁) (b.liveEntry j) := ⟨j,hj,miss.1,rfl⟩
      refine ⟨xs++[b.liveEntry j],append₂ hv (.cons hm .nil),?_⟩
      intro side
      rw [Blocks.zero_eq,mass_concat]
      have h₁ := hbal side
      have h₂ := D.finish b j hj side
      have h₃ := D.upper a 0 side
      rw [show mass side [b.liveEntry j] = quantity side (b.liveEntry j).tape by simp [mass]]
      
      omega
    | succ i => exact ih _ (by simpa [Blocks.size] using hi)

omit [Fintype E] in
private theorem Commit.labelsEq (h : a.Commit b cap es) : b.q.labels = a.q.labels := by
  obtain ⟨_,_,ps,_,m,_,_,_,_,_,hl,_⟩ := h
  exact hl

omit [Fintype E] in
private theorem Burst.labelsEq (h : Burst a tape b) : b.q.labels = a.q.labels := by
  induction h with
  | nil => rfl
  | cons win _ ih => exact ih.trans win.labelsEq

theorem Blocks.labelsEq (u : Blocks a tape out k) (i : ℕ) (hi : i < u.size) :
    (u.stateAt i).q.labels = a.q.labels := by
  induction u generalizing i with
  | last =>
    have he : i=0 := by simpa [Blocks.size] using hi
    rw [he,Blocks.zero_eq]
  | more w miss rest _ ih =>
    cases i with
    | zero => rw [Blocks.zero_eq]
    | succ i =>
      have he := ih i (by simpa [Blocks.size] using hi)
      exact he.trans (miss.effects.2.2.trans w.labelsEq)

/-- Exact collected chronological lists with no repeated effective
first-entry charge; the per-epoch cap follows from Entry.result. -/
def Blocks.replay (D : Debit c F₀ F₁) (u : Blocks a tape out k) (hlen : a.q.labels.length ≤ n)
    (i : ℕ) : Replay r n (u.successes i) :=
  if hi : i < u.size then by
    let e := Classical.choose (u.debit D i hi)
    have h := Classical.choose_spec (u.debit D i hi)
    refine ⟨e.length,fun j => e.getD j a.entry,?_,?_,?_⟩
    · exact h.1.length_eq ▸ u.count i
    · rw [mass_range];exact h.2 false
    · rw [mass_range]
      have hz := h.2 true
      have hb : (u.stateAt i).q.labels.length ≤ n := by rw [u.labelsEq i hi];exact hlen
      exact hz.trans hb
  else ⟨0,fun _ => a.entry,by omega,by simp,by simp⟩

def Blocks.steps (D : Debit c F₀ F₁) (u : Blocks a tape out k)
    (hr : 0 < r) (hn : r ≤ n) (hlen : a.q.labels.length ≤ n) (hinit : a.state.deficit = r) :
    WMI.Cost.Trace.Steps c n where
  size := u.size
  rankPos := hr
  width := hn
  snap := fun i => (u.stateAt i).snapshot
  k := u.successes
  tries := u.replay D hlen
  initial := by simpa only [Stage.snapshot,u.zero_eq] using hinit
  finish := by simpa only [Stage.snapshot,u.end_eq] using u.finish
  decrease := u.decrease
  progress := u.progress
  adjustment := u.advance

theorem Blocks.perfect_same (D : Debit c F₀ F₁) (u : Blocks a tape out k)
    (hr : 0 < r) (hn : r ≤ n) (hlen : a.q.labels.length ≤ n) (hinit : a.state.deficit = r) :
    (u.steps D hr hn hlen hinit).perfect.b = (out.q.hp.finish u.finish).b := by
  unfold WMI.Cost.Trace.Steps.perfect Blocks.steps
  simp only [u.end_eq,Stage.snapshot]

end
end WMI.GX.Net.Priority.Stage


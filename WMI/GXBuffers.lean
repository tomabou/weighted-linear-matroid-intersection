import WMI.GXSpine
import WMI.CostBlocks

/-!
# Blockwise buffers use the actual replayed pivot streams

Each chronological stack contributes one swap per entering label on
each side. The buffer count comes from flattening the concrete move
lists at each real same-price block, not a repartition of the aggregate
number of pivots.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {s : c.At} {x y : Labels E r}
variable {k i : Fin r} {vs : List (V E r)} {ins outs : List E}
variable {v₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {fs₀ : List F₀} {fs₁ : List F₁}

theorem Segments.width [DecidableEq E] (p : Priority E r) (seq : Segments s x y k i vs ins outs)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁)
    (hc₀ : ∀ t, t ∈ fs₀) (hc₁ : ∀ t, t ∈ fs₁) :
    let path := ((false,s.b₀ i)::vs).map (p.node s)
    (p.projectLeft v₀ fs₀ path).length = ins.length ∧
      (p.projectRight v₁ fs₁ path).length = ins.length := by
  induction seq with
  | @done i j a ch ht =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address hb₀ hb₁
    obtain ⟨hl,hr⟩ := ch.heads (p:=p) (vs:=[]) hb₀ hb₁ hc₀ hc₁ hu hv
    unfold four at hl hr
    dsimp only
    rw [hl,hr]
    exact ⟨rfl,rfl⟩
  | @more i j l a b vs ins outs ch hr hnxt tail ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address hb₀ hb₁
    obtain ⟨hl,hq⟩ := ch.heads (p:=p) (vs:=(false,s.b₀ l)::vs) hb₀ hb₁ hc₀ hc₁ hu hv
    unfold four at hl hq
    dsimp only at ih ⊢
    simp only [hl,hq,List.length_cons,ih.1,ih.2,and_self]

theorem moves_in_blocks {α β : Type} (f : α → List β) (t : ℕ → List α) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((t i).flatMap f).length) =
      (((List.range n).flatMap t).flatMap f).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,List.range_succ,List.flatMap_append,List.flatMap_append,
      List.length_append,ih]
    simp

namespace Stage
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {a b out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {cap : ℕ} {es : List Event}

def Receipt.left (rec : Receipt c F₀ F₁) : List (Table.Move (Fin r) F₀) :=
  if rec.2.2.any (fun e => cost e == .win) then
    ((Stack.exchanges rec.2.2).map rec.1.q.stream₀).getD []
  else []

def Receipt.right (rec : Receipt c F₀ F₁) : List (Table.Move F₁ (Fin r)) :=
  if rec.2.2.any (fun e => cost e == .win) then
    ((Stack.exchanges rec.2.2).map rec.1.q.stream₁).getD []
  else []

theorem Commit.width (h : a.Commit b cap es) (hr : 0 < r) :
    ∃ ps, Stack.exchanges es = some ps ∧
      (a.q.stream₀ ps).length = (Stack.back ps.reverse).length / 4 ∧
      (a.q.stream₁ ps).length = (Stack.back ps.reverse).length / 4 := by
  obtain ⟨ps,parsed,i,z,k,vs,ins,outs,hi,hvs,seq,_,_,len,_⟩ :=
    doubling_moves a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr
      a.q.grid.left a.q.grid.right a.q.hc₀ a.q.hc₁ (a.exact.mp h.1) h.2.1
  have width := seq.width a.p a.q.grid.left a.q.grid.right a.q.hc₀ a.q.hc₁
  dsimp only at width
  rw [hvs] at width
  rw [List.length_reverse] at len
  refine ⟨ps,parsed,?_⟩
  rw [len,Nat.mul_div_cancel _ (by decide : 0 < 4)]
  exact width

variable [Fintype E]

theorem Journey.streams (j : a.Journey tape out) (hr : 0 < r) :
    (tape.flatMap Receipt.left).length = (pivotCounts tape).sum ∧
      (tape.flatMap Receipt.right).length = (pivotCounts tape).sum := by
  induction j with
  | finish => exact ⟨rfl,rfl⟩
  | @direct a b out cap es tail step rest ih =>
    obtain ⟨ps,parsed,wl,wr⟩ := step.width hr
    have win : es.any (fun e => cost e == .win) = true := by simpa using step.2.1
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,ih.1,ih.2]
    simp only [pivotCounts,Receipt.left,Receipt.right,List.filterMap_cons,win,parsed]
    simp [wl,wr]
  | @adjust a b d out cap es cap' es' tail miss step rest ih =>
    obtain ⟨ps,parsed,wl,wr⟩ := step.width hr
    have win : es'.any (fun e => cost e == .win) = true := by simpa using step.2.1
    have no : es.any (fun e => cost e == .win) = false := by simpa using miss.2.1
    simp only [List.flatMap_cons,List.length_append,ih.1,ih.2,pivotCounts,Receipt.left,
      Receipt.right,List.filterMap_cons,win,no,parsed]
    simp [wl,wr]

variable {n l : ℕ}

def Blocks.flushLeft (u : Blocks a tape out l) (j : ℕ) :=
  ((u.epochs j).flatMap Receipt.left).length

def Blocks.flushRight (u : Blocks a tape out l) (j : ℕ) :=
  ((u.epochs j).flatMap Receipt.right).length

noncomputable def Journey.buffers (j : a.Journey tape out) (u : Blocks a tape out l)
    (steps : WMI.Cost.Trace.Steps c n) (sz : steps.size = u.size)
    (paths : WMI.Cost.Trace.Successes c)
    (link : (List.ofFn fun i => (paths.enter i).length) = pivotCounts tape) :
    WMI.Cost.Buffers steps.scale paths.paths := by
  refine ⟨u.flushLeft,u.flushRight,?_⟩
  change (∑ i ∈ Finset.range steps.size, (u.flushLeft i + u.flushRight i)) = _
  unfold Blocks.flushLeft Blocks.flushRight
  obtain ⟨hl,hr⟩ := j.streams steps.rankPos
  rw [sz,Finset.sum_add_distrib,moves_in_blocks,moves_in_blocks,u.flatten,hl,hr,←link,
    List.sum_ofFn,←two_mul,Finset.sum_fin_eq_sum_range]
  rfl

end Stage
end WMI.GX.Net.Priority

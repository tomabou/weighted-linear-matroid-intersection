import WMI.GXCodes
import WMI.GXSolver

/-!
# Replacing every large price difference in the static scheduler

The exact prices at restart are the ones *after* the dead-end edits
of the failed search. On that state, the coded row/column gaps give
the identical trace of waves, identical distances and hence identical
relabeling. Only the single mate arc per ordinary label can still need
a scalar price operation. This is not yet the packed machine program.
-/

namespace WMI.GX.Dist.Wave
open Dial

variable {U : Type} [DecidableEq U] {adj other : Adjacency U} {H : ℕ}

def truncate (H : ℕ) (e : Edge U) := {e with len := min H e.len}

theorem flows_agree (vs : List U) (same : ∀ v, (other v).map (truncate H) =
    (adj v).map (truncate H)) (fuel : ℕ) (st : Mark U) :
    flow H vs other fuel st = flow H vs adj fuel st := by
  have aligned (s : Mark U) : batch H vs other s = batch H vs adj s := by
    have hh : ((front vs s).flatMap other).map (truncate H) =
        ((front vs s).flatMap adj).map (truncate H) := by
      generalize front vs s = xs
      induction xs with
      | nil => rfl
      | cons u xs ih => simp only [List.flatMap_cons,List.map_append,same,ih]
    unfold truncate at hh
    simp only [batch,hh]
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    rw [flow,flow]
    simp only [aligned,ih]

end WMI.GX.Dist.Wave

namespace WMI.GX.Net
open WMI.GX.Dist

variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r} {labels : List E}

namespace Lane

def codedGap (s : c.At) (x y : Labels E r) (e : Edge (V E r)) :=
  let lc := encode (table (radix r) (x ∘ s.b₀)) (radix r) ∘ x
  let rc := encode (table (radix r) (y ∘ s.b₁)) (radix r) ∘ y
  match e.src.1,e.dst.1 with
  | false,false => gap (5*r+1) (radix r) (lc e.src.2) (lc e.dst.2)
  | true,true => gap (5*r+1) (radix r) (rc e.dst.2) (rc e.src.2)
  | _,_ => min (5*r+1) e.len

theorem codedGap_exact {Δ : ℕ} (h : Prices c s x y Δ) {e : Edge (V E r)}
    (a : Arc s x y e) : codedGap s x y e = min (5*r+1) e.len := by
  cases a with
  | forward e hm => rfl
  | back e hm => rfl
  | left e i hm hn => exact delta_eq (x ∘ s.b₀) i (h.left i e hn)
  | right e i hm hn => exact delta_eq (y ∘ s.b₁) i (h.right i e hn)

end Lane

variable [DecidableEq E] [DecidableEq K]

def shortRows (s : c.At) (x y : Labels E r) (labels : List E) (v : V E r) :=
  (rows s x y labels v).map fun e => {e with len := Lane.codedGap s x y e}

def shortWaves (s : c.At) (x y : Labels E r) (labels : List E) :=
  Wave.search (5*r+1) (initial s) (vertices labels r) (shortRows s x y labels) r

theorem sameWaves {Δ : ℕ} (h : Prices c s x y Δ) (hl : ∀ e, e ∈ labels) :
    shortWaves s x y labels = waves s x y labels := by
  apply Wave.flows_agree
  intro v
  rw [shortRows,List.map_map]
  apply List.map_congr_left
  intro e he
  have hmem := ((rows_source (s:=s) (x:=x) (y:=y) hl v e).mp he).1
  have hArc := (mem_edges hl _).mp hmem
  simp [Function.comp_apply,Wave.truncate,Lane.codedGap_exact h hArc]

variable [Fintype E]

theorem short_exact {Δ : ℕ} (h : Prices c s x y Δ) (hl : ∀ e, e ∈ labels) (nd : labels.Nodup) :
    let result := shortWaves s x y labels
    result.2.label = run (edges s x y labels) (initial s) (Fintype.card (V E r)) ∧
    result.1.length ≤ 29*r+5 ∧ result.1.flatten.Nodup := by
  rw [sameWaves h hl]
  exact waves_exact s x y hl nd

namespace Priority.Stage
open WMI.Search
variable {F₀ F₁ : Type} [DecidableEq F₀] [DecidableEq F₁]
variable {a b : Stage c F₀ F₁} {cap : ℕ} {es : List Event}

theorem Restart.short (h : a.Restart b cap es) (hr : 0 < r) (nd : a.q.labels.Nodup) :
    let xe := a.p.editedLeft a.state es a.x
    let ye := a.p.editedRight a.state es a.y
    let pe := a.p.editedPriority a.q.top es
    let result := shortWaves a.state xe ye a.q.labels
    let d := result.2.label
    result.1.length ≤ 29*r+5 ∧ result.1.flatten.Nodup ∧
    ∃ D : ℕ, 0 < D ∧ D < 5*r+1 ∧
      (∃ i k, a.state.b₁ i = .inr k ∧ d (true,.inr k) = D) ∧
      (∀ i k, a.state.b₁ i = .inr k → D ≤ d (true,.inr k)) ∧
      b.state = a.state ∧ b.delta = a.delta + D ∧
      b.p = pe.next a.q.labels d (a.q.top + es.length) D ∧
      b.x = lowerPrice xe (fun z => d (false,z)) D ∧
      b.y = raisePrice ye (fun z => d (true,z)) D := by
  intro xe ye pe result d
  obtain ⟨he,len,once⟩ := short_exact (a.q.priced hr (a.exact.mp h.1)) a.q.hl nd
  refine ⟨len,once,?_⟩
  change d = _ at he
  rw [he]
  obtain ⟨_,_,D,hD,hmax,hmin,hall,hs,hd,hp,hx,hy,_⟩ := h
  exact ⟨D,hD,hmax,hmin,hall,hs,hd,hp,hx,hy⟩

theorem Journey.distinct {out : Stage c F₀ F₁}
    {tape : List (Stage c F₀ F₁ × ℕ × List Event)}
    (j : a.Journey tape out) (nd : a.q.labels.Nodup) :
    ∀ t ∈ tape, t.1.q.labels.Nodup := by
  have next {u v : Stage c F₀ F₁} {k : ℕ} {events : List Event}
      (h : u.Commit v k events) (hh : u.q.labels.Nodup) : v.q.labels.Nodup := by
    obtain ⟨_,_,ps,_,m,_,_,_,_,_,he,_⟩ := h
    rwa [he]
  induction j with
  | finish => simp
  | direct step _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨nd,ih (next step nd)⟩
  | @adjust a b d out cap es cap' es' tail miss step rest ih =>
    have hb : b.q.labels.Nodup := miss.effects.2.2.symm ▸ nd
    rw [List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨nd,hb,ih (next step hb)⟩

end Priority.Stage
end WMI.GX.Net

namespace WMI.GX.Solver

theorem labels_distinct (n r : ℕ) : (labels n r).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map Sum.inr_injective,?_⟩
  intro v hv u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
  simp

end WMI.GX.Solver

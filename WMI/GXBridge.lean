import WMI.GXNetwork
import WMI.GXCut
import Mathlib.Data.List.Dedup

/-!
# Connecting the price-update path to the frozen recursive search

The graph is derived from the actual ordinary columns, basis slots and
nonzero entries. A permanent target mask is shared by both regions of
the cut. No reachability property is assumed of the split search.
-/
namespace WMI.GX.Net

open WMI.Search
open WMI.Search.Cut

variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}

structure Priority (E : Type) (r : ℕ) where
  tag : E ⊕ Fin r → ℕ
  inj : Function.Injective tag
  t : Bool → ℕ → ℕ

namespace Priority

def rank (p : Priority E r) : Node → ℕ
  | .source i n => 2 * p.t i n + 1
  | .target i n => 2 * p.t i n

/-- Only local weak inequalities at tight exchanges and strict mate
inequalities are required. -/
structure Valid (p : Priority E r) (s : c.At) (x y : Labels E r) : Prop where
  left : ∀ i e, ¬ matched s e → s.A₀ i (.inl e) ≠ 0 → x (s.b₀ i) = x (.inl e) →
    p.t false (p.tag (.inl e)) ≤ p.t false (p.tag (s.b₀ i))
  right : ∀ i e, ¬ matched s e → s.A₁ i (.inl e) ≠ 0 → y (s.b₁ i) = y (.inl e) →
    p.t true (p.tag (s.b₁ i)) ≤ p.t true (p.tag (.inl e))
  paired : ∀ e, matched s e → p.t false (p.tag (.inl e)) < p.t true (p.tag (.inl e))
  free : ∀ e, ¬ matched s e → p.t true (p.tag (.inl e)) < p.t false (p.tag (.inl e))

variable [DecidableEq E]

def node (p : Priority E r) (s : c.At) : V E r → Node
  | (false, .inr j) => .source false (p.tag (.inr j))
  | (true, .inr j) => .target true (p.tag (.inr j))
  | (false, .inl e) =>
    if matched s e then .source false (p.tag (.inl e)) else .target false (p.tag (.inl e))
  | (true, .inl e) =>
    if matched s e then .target true (p.tag (.inl e)) else .source true (p.tag (.inl e))

theorem basic_left (p : Priority E r) (s : c.At) (i : Fin r) :
    p.node s (false,s.b₀ i) = .source false (p.tag (s.b₀ i)) := by
  cases he : s.b₀ i with
  | inr => rfl
  | inl e => simp [node, show matched s e from ⟨i,he⟩]

theorem basic_right (p : Priority E r) (s : c.At) (i : Fin r) :
    p.node s (true,s.b₁ i) = .target true (p.tag (s.b₁ i)) := by
  cases he : s.b₁ i with
  | inr => rfl
  | inl e =>
    have hm : matched s e := by
      have h := s.aligned (s.ρ.symm i)
      rw [Equiv.apply_symm_apply,he] at h
      refine ⟨s.ρ.symm i,?_⟩
      generalize s.b₀ (s.ρ.symm i) = z at h ⊢
      cases h; rfl
    simp [node,hm]

variable {p : Priority E r} {Δ : ℕ}

theorem decrease (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    {a : Dist.Edge (V E r)} (ha : Arc s x y a) (hz : a.len = 0) :
    p.rank (p.node s a.dst) < p.rank (p.node s a.src) := by
  cases ha with
  | back e hm =>
    have := ht.paired e hm
    simp [back,node,hm,rank]
    omega
  | forward e hm =>
    have := ht.free e hm
    simp [forward,node,hm,rank]
    omega
  | left e i hm hn =>
    simp only [left] at hz ⊢
    have := hp.left i e hn
    have := ht.left i e hm hn (by omega)
    rw [p.basic_left]
    simp only [node,ite_eq_right hm,rank]
    omega
  | right e i hm hn =>
    simp only [right] at hz ⊢
    have := hp.right i e hn
    have := ht.right i e hm hn (by omega)
    rw [p.basic_right]
    simp only [node,ite_eq_right hm,rank]
    omega

def adjacent (p : Priority E r) (s : c.At) (es : List (Dist.Edge (V E r)))
    (u v : Node) : Bool :=
  es.any (fun a => decide (a.len = 0 ∧ p.node s a.src = u ∧ p.node s a.dst = v))

theorem adjacent_iff {es : List (Dist.Edge (V E r))} {u v : Node} :
    p.adjacent s es u v = true ↔
      ∃ a ∈ es, a.len = 0 ∧ p.node s a.src = u ∧ p.node s a.dst = v := by
  simp [adjacent]

/-- Numeric t is primary. Descending rank refines it; equal-rank
targets use the smaller tag. Sources never enter this list. -/
def ordered (p : Priority E r) (u v : Node) : Bool :=
  decide (p.rank v < p.rank u ∨ (p.rank u = p.rank v ∧
    (match u with | .target _ t | .source _ t => t) ≤
    (match v with | .target _ t | .source _ t => t)))

def columns (p : Priority E r) (s : c.At) (labels : List E) : Seen :=
  ((labels.map (fun e => Node.target false (p.tag (.inl e))) ++
    (List.finRange r).map (fun i => Node.target true (p.tag (s.b₁ i)))).dedup).mergeSort p.ordered

omit [DecidableEq E] in
theorem col_left (p : Priority E r) (s : c.At) {labels : List E} (hl : ∀ e, e ∈ labels)
    (e : E) : Node.target false (p.tag (.inl e)) ∈ p.columns s labels := by
  rw [columns,List.mem_mergeSort,List.mem_dedup]
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e,hl e,rfl⟩))

omit [DecidableEq E] in
theorem col_right (p : Priority E r) (s : c.At) (labels : List E)
    (i : Fin r) : Node.target true (p.tag (s.b₁ i)) ∈ p.columns s labels := by
  rw [columns,List.mem_mergeSort,List.mem_dedup]
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,by simp,rfl⟩))

variable [DecidableEq K] {labels : List E}

def freeze (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ) : Frozen where
  adj := p.adjacent s (edges s x y labels)
  rank := p.rank
  decrease := by
    intro u v he
    obtain ⟨a,ha,hz,rfl,rfl⟩ := adjacent_iff.mp he
    exact decrease hp ht ((mem_edges hl _).mp ha) hz
  cols := p.columns s labels
  distinct := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  spent := mask
  cut := cut

def seeds (p : Priority E r) (s : c.At) (f : Frozen) : List Seed :=
  (List.finRange r).filterMap fun i =>
    match s.b₀ i with
    | .inr j => some (i.val, f.part (.source false (p.tag (.inr j))))
    | .inl _ => none

omit [DecidableEq E] [DecidableEq K] in
theorem seed_mem (p : Priority E r) (s : c.At) (f : Frozen)
    (i j : Fin r) (he : s.b₀ i = .inr j) :
    (i.val, f.part (.source false (p.tag (.inr j)))) ∈ p.seeds s f :=
  List.mem_filterMap.mpr ⟨i,by simp,by simp [he]⟩

variable (hp : Prices c s x y Δ) (ht : p.Valid s x y) (hl : ∀ e, e ∈ labels)
variable (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem adj_iff {u v : Node} :
    (freeze hp ht hl mask cut).adj u v = true ↔
      ∃ a, Arc s x y a ∧ a.len = 0 ∧ p.node s a.src = u ∧ p.node s a.dst = v := by
  simp only [freeze,adjacent_iff,mem_edges hl]

theorem terminal (k : Fin r) :
    let f := freeze hp ht hl mask cut
    Reach.Terminal f.dag (f.part (p.node s (true,.inr k))) := by
  apply Frozen.terminal
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a,ha,_,hs,_⟩ := (adj_iff hp ht hl mask cut).mp h
  cases ha with
  | back e hm =>
    simp [back,node,hm] at hs
    have hz := p.inj hs
    cases hz
  | forward e hm => simp [forward,node,hm] at hs
  | left e i hm hn => simp only [left,p.basic_left] at hs; cases hs
  | right e i hm hn => simp [right,node,hm] at hs

/-- A route must pass the spent-target test on each exchange. Following a
mate does not re-test the already exposed target. -/
def allowed (mask : Bool → ℕ → Bool) : Node → Prop
  | .target i t => mask i t = false
  | .source _ _ => True

inductive Visible (p : Priority E r) (s : c.At) (x y : Labels E r) (mask : Bool → ℕ → Bool) :
    V E r → Prop
  | root (i j : Fin r) (he : s.b₀ i = .inr j) : Visible p s x y mask (false,.inr j)
  | step {u v : V E r} (h : Visible p s x y mask u) (ha : Arc s x y ⟨u,v,0⟩)
      (hv : allowed mask (p.node s v)) : Visible p s x y mask v

omit [DecidableEq K] in
theorem fresh (p : Priority E r) {v : V E r} (h : TightPath s x y v) :
    Visible p s x y (fun _ _ => false) v := by
  induction h with
  | root i j he => exact .root i j he
  | @step u v _ ha ih =>
    apply Visible.step ih ha
    cases p.node s v <;> simp [allowed]

theorem visible_path {v : V E r} (h : Visible p s x y mask v) :
    let f := freeze hp ht hl mask cut
    Reach.Path f.dag (p.seeds s f) (f.part (p.node s v)) := by
  let f := freeze hp ht hl mask cut
  have hedge (a : Dist.Edge (V E r)) (ha : Arc s x y a) (hz : a.len = 0) :
      f.adj (p.node s a.src) (p.node s a.dst) = true :=
    (adj_iff hp ht hl mask cut).mpr ⟨a,ha,hz,rfl,rfl⟩
  have hstep (a : Dist.Edge (V E r)) (ha : Arc s x y a) (hz : a.len = 0)
      (hv : allowed mask (p.node s a.dst))
      (hs : Reach.Path f.dag (p.seeds s f) (f.part (p.node s a.src))) :
      Reach.Path f.dag (p.seeds s f) (f.part (p.node s a.dst)) := by
    have hx := hedge a ha hz
    cases ha with
    | back e hm =>
      simp only [back,node,ite_eq_left hm] at hx hs ⊢
      exact Frozen.follow hs hx
    | forward e hm =>
      simp only [forward,node,ite_eq_right hm] at hx hs ⊢
      exact Frozen.follow hs hx
    | left e i hm _ =>
      simp only [left,p.basic_left] at hx hv hs ⊢
      simp only [node,ite_eq_right hm,allowed] at hx hv ⊢
      apply Frozen.exchange hs (p.col_left s hl e)
      exact (Bool.and_eq_true _ _).mpr ⟨hx, by simp [f, freeze, hv]⟩
    | right e i hm _ =>
      simp only [right,p.basic_right] at hx hv hs ⊢
      simp only [node,ite_eq_right hm,allowed] at hx hv hs
      apply Frozen.exchange hs (p.col_right s labels i)
      exact (Bool.and_eq_true _ _).mpr ⟨hx, by simp [f, freeze, hv]⟩
  induction h with
  | root i j he => exact .seed i.val _ (p.seed_mem s f i j he)
  | step _ ha hv ih => exact hstep _ ha rfl hv ih

/-- Fresh Step, arbitrary split, with no induction hypothesis about
completeness of the recursive search itself. -/
theorem emits {k : Fin r} (h : TightPath s x y (true,.inr k)) :
    let f := freeze hp ht hl (fun _ _ => false) cut
    ∃ a ∈ reference f.dag (p.seeds s f) [] [], Search.total a = .win := by
  exact (visible_path hp ht hl _ cut (fresh p h)).win (terminal hp ht hl _ cut k)

end Priority
end WMI.GX.Net


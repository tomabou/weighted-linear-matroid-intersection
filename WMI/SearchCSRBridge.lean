import WMI.SearchCSREngine
import WMI.SearchEmitBridge

/-!
# The actual frozen graph and the materialized-row driver

The orientation costs are determined by the actual column labels
and actual basis slots, not by a supplied degree or visited list.
-/
namespace WMI.Search.Emit.CSR

def vertices (w : ℕ) : Finset Node :=
  ((List.range w).flatMap fun i =>
    [Node.source false i,.source true i,.target false i,.target true i]).toFinset

theorem vertex {w : ℕ} {v : Node} :
    v ∈ vertices w ↔ Parser.label v < w := by
  rcases v with ⟨_|_,g⟩|⟨_|_,g⟩ <;> simp [vertices,Parser.label]

def middle (r N w : ℕ) := start r N + 64*(w+r)
def limit (r N w : ℕ) := middle r N w + 8*(w+r) + r*w+r*w

theorem room {r N w : ℕ} {v : Node}
    (hv : v ∈ vertices (w+r)) : slot r N v + 4 < middle r N w := by
  rw [vertex] at hv
  unfold middle slot
  have : knd v ≤ 6 := by rcases v with ⟨_|_,g⟩|⟨_|_,g⟩ <;> simp [knd]
  omega

end WMI.Search.Emit.CSR

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Emit WMI.Search.Emit.CSR WMI.RAM
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A A' : Stage c F₀ F₁} {lo b k base keys p n N cap l h : ℕ} {s : State b}
variable {σ₀ : F₀ ≃ Fin n} {σ₁ : F₁ ≃ Fin n} {es : List Event}

omit [DecidableEq E] [DecidableEq K] in
theorem NormalTags.bounded (h : A.NormalTags) (z : E ⊕ Fin r) :
    A.p.tag z < A.q.labels.length+r := by
  cases z with
  | inl e => have := h.1 e; omega
  | inr i => rw [h.2 i];omega

theorem csr_left (A : Stage c F₀ F₁) (g : ℕ) :
    (A.q.graph.kids (.source false g)).length ≤ A.q.labels.length := by
  rw [Frozen.kids,List.length_map]
  have nd := row_nodup A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut false g
  let l := A.q.labels.map (fun e => A.p.tag (.inl e))
  suffices A.q.graph.row A.q.graph.cols false g ⊆ l from
    (nd.subperm this).length_le.trans (by simp [l])
  intro t ht
  obtain ⟨_,_,e,_,eq,_⟩ := (row_left A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mp ht
  exact List.mem_map.mpr ⟨e,A.q.hl e,eq⟩

theorem csr_right (A : Stage c F₀ F₁) (g : ℕ) :
    (A.q.graph.kids (.source true g)).length ≤ r := by
  rw [Frozen.kids,List.length_map]
  have nd := row_nodup A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut true g
  let l := (List.finRange r).map (fun i => A.p.tag (A.state.b₁ i))
  suffices A.q.graph.row A.q.graph.cols true g ⊆ l from
    (nd.subperm this).length_le.trans (by simp [l])
  intro t ht
  obtain ⟨_,i,_,_,eq,_⟩ := (row_right A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mp ht
  exact List.mem_map.mpr ⟨i,by simp,eq⟩

theorem NormalTags.closed (h : A.NormalTags) (v : Node)
    (hv : v ∈ vertices (A.q.labels.length+r)) (w : Node) (hw : w ∈ A.q.graph.kids v) :
    w ∈ vertices (A.q.labels.length+r) := by
  rw [vertex] at hv ⊢
  cases v with
  | target i t =>
    rw [Frozen.kids] at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw;exact hv
    · simp at hw
  | source i g =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    cases i with
    | false =>
      obtain ⟨_,_,e,_,rfl,_⟩ := (row_left A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mp ht
      exact h.bounded (.inl e)
    | true =>
      obtain ⟨_,i,_,_,rfl,_⟩ := (row_right A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mp ht
      exact h.bounded (A.state.b₁ i)

def chart (A : Stage c F₀ F₁) (N b : ℕ) (tags : A.NormalTags)
    (fit : limit r N A.q.labels.length < 2^b) : Chart b A.q.graph where
  r := r
  n := N
  mid := middle r N A.q.labels.length
  stop := limit r N A.q.labels.length
  reserve := Nat.le_add_right _ _
  endBound := by unfold limit;omega
  fits := fit
  nodes := vertices (A.q.labels.length+r)
  closed := tags.closed
  inRange := fun _ hv => CSR.room hv
  left := A.q.labels.length
  right := r
  length := by
    intro i g _
    cases i
    · exact A.csr_left g
    · exact A.csr_right g

structure CSRFeed (A : Stage c F₀ F₁) (N lo : ℕ) (s : State b) (base keys p : ℕ) : Prop where
  fit : SeedRAM.Fit b (A.seedJob base keys p lo)
  tags : A.NormalTags
  clock : 2*A.q.top+1 < 2^b
  args : SeedRAM.Args s (A.seedJob base keys p lo)
  resident : Resident s A base keys lo
  width : 11 < 2^b
  arena : CSR.limit r N A.q.labels.length ≤ p
  high : Emit.queue p r A.q.labels.length + eventMax r A.q.labels.length < 2^b
  space : CSR.limit r N A.q.labels.length < 2^b
  rows : (A.chart N b tags space).Image s.mem ([],[]) A.q.graph.kids

def csrCost (A : Stage c F₀ F₁) (lo : ℕ) :=
  let ts := (A.liveEntry lo).tape
  22*(r-lo)+51+138*(answer ts).length+
    7*A.q.labels.length * quantity false ts + 7*r * quantity true ts

theorem CSRFeed.ready (h : CSRFeed A N lo s base keys p) :
    Feed A lo (A.chart N b h.tags h.space).engine s base keys p 0 := by
  refine ⟨h.fit,h.tags,h.clock,h.args,h.resident,h.width,h.arena,h.high,
    h.rows.starting,?_⟩
  intro _ j _ _
  exact vertex.mpr (h.tags.bounded (.inr j))

variable [DecidableEq F₀] [DecidableEq F₁]
theorem csr_program [Fintype E] (choice : A.Commit A' cap es ∨ A.Restart A' cap es)
    (hr : 0 < r) (cur : A.q.Cursor lo)
    (g : CSRFeed A N lo s base keys p) (text : (driver CSR.code).span < 2^b)
    (left : s.reg 178 = word b l) (right : s.reg 179 = word b h)
    (L : Parser.Bank s l (CSR.start r N) (A.p.tag ∘ A.q.v₀.basic) (A.p.tag ∘ A.q.v₀.free) σ₀)
    (R : Parser.Bank s h (CSR.start r N) (A.p.tag ∘ A.q.v₁.basic) (A.p.tag ∘ A.q.v₁.free) σ₁) :
    let e := A.liveEntry lo
    let out := answer e.tape
    A.liveDispatch lo = some (e.accepted r A.q.labels.length,out) ∧
    ∃ t clocks, run (compile (driver CSR.code)) clocks (word b 0) s = some t ∧
      clocks ≤ csrCost A lo ∧
      (∀ i : Word b, i.val < CSR.start r N → t.mem i = s.mem i) ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) out ∧ A'.q.Cursor (t.reg 141).val ∧
      ((A.Restart A' cap es ∧ t.reg 170 = word b 1 ∧ t.reg 141 = word b 0) ∨
       (A.Commit A' cap es ∧ t.reg 170 = word b 0 ∧
         ∃ ps m ms, Stack.exchanges out = some ps ∧ A.q.stream₀ ps = m::ms ∧
           Parser.Queue t σ₀ σ₁ (Emit.queue p r A.q.labels.length) (A.q.stream₀ ps) (A.q.stream₁ ps) ∧
           PivotCache.Labels.Args t base l m.g (σ₀ m.h) ∧ (t.reg 141).val = A.q.nextCursor lo out ∧
           A'.q.v₀ = A.q.v₀.applyLeft (A.q.stream₀ ps) ∧
           A'.q.v₁ = A.q.v₁.applyRight (A.q.stream₁ ps))) := by
  have eq : csrCost A lo =
      probeCost A lo 0 (A.chart N b g.tags g.space).engine.fees := by
    change csrCost A lo = probeCost A lo 0 ⟨64,7*A.q.labels.length,7*r⟩
    simp [csrCost,probeCost]
  let C := A.chart N b g.tags g.space
  have first : C.engine.first = CSR.start r N := rfl
  have text' : (driver C.engine.code).span < 2^b := by rw [C.uniform]; exact text
  rw [← first] at L R
  have result := probe_program (eg:=C.engine) choice hr cur g.ready text' left right L R
  rw [C.uniform,first,← eq] at result
  exact result

end WMI.GX.Net.Priority.Stage

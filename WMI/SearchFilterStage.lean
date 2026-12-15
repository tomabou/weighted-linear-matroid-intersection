import WMI.SearchFilterCut

/-!
# Frozen sheet exchange cells

Availability is a structural notion only: a compatible source and
target tag, an ordinary free label, and a target not spent at step
entry or on a preceding path. It makes no assertion about values,
tightness or pair eligibility. Actual field values and both signed
prices are independently checked against their slot operands.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Cross WMI.RAM WMI.GX.Bits WMI.GX.Net.Lane
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A A' : Stage c F₀ F₁} {lo b k base keys p n N cap l h : ℕ} {s : State b}
variable {a z g da d : ℕ} {codec : Packed.Codec K} {v w : Node}


def pairData (A : Stage c F₀ F₁) (v w : Node) (value : K)
    (prices : Fin r → ℤ) (i : Fin r) (x : ℤ) :=
  (∃ e, v = .source false (A.p.tag (A.state.b₀ i)) ∧
    w = .target false (A.p.tag (.inl e)) ∧ ¬ matched A.state e ∧
    A.q.mask false (A.p.tag (.inl e)) = false ∧
    value = A.state.A₀ i (.inl e) ∧ prices = A.x ∘ A.state.b₀ ∧ x = A.x (.inl e)) ∨
  (∃ e, v = .source true (A.p.tag (.inl e)) ∧
    w = .target true (A.p.tag (A.state.b₁ i)) ∧ ¬ matched A.state e ∧
    A.q.mask true (A.p.tag (A.state.b₁ i)) = false ∧
    value = A.state.A₁ i (.inl e) ∧ prices = A.y ∘ A.state.b₁ ∧ x = A.y (.inl e))

theorem pair_iff (hw : w ∈ A.q.graph.cols) :
    A.q.graph.dag.support v w = true ↔
      ∃ value prices i x, A.pairData v w value prices i x ∧ value ≠ 0 ∧ prices i = x := by
  constructor
  · intro h
    cases v with
    | target => contradiction
    | source side src =>
      cases w with
      | source => contradiction
      | target side' dst =>
        have edge : side = side' ∧ A.q.graph.edge side src dst = true := by
          simp only [Graph.support,Bool.and_eq_true,beq_iff_eq] at h; exact h
        obtain ⟨rfl,ht⟩ := edge
        have mem := (A.q.graph.mem_row _ _ _ _).mpr ⟨hw,ht⟩
        cases side with
        | false =>
          obtain ⟨active,i,e,rfl,rfl,un,hn,eq⟩ :=
            (row_left A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mp mem
          exact ⟨_,A.x ∘ A.state.b₀,i,_,.inl ⟨e,rfl,rfl,un,active,rfl,rfl,rfl⟩,hn,eq⟩
        | true =>
          obtain ⟨active,i,e,rfl,rfl,un,hn,eq⟩ :=
            (row_right A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mp mem
          exact ⟨_,A.y ∘ A.state.b₁,i,_,.inr ⟨e,rfl,rfl,un,active,rfl,rfl,rfl⟩,hn,eq⟩
  · rintro ⟨value,prices,i,x,hh,hn,eq⟩
    rcases hh with ⟨e,rfl,rfl,un,act,rfl,rfl,rfl⟩ | ⟨e,rfl,rfl,un,act,rfl,rfl,rfl⟩
    · have mem := (row_left A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mpr
        ⟨act,i,e,rfl,rfl,un,hn,eq⟩
      exact (A.q.graph.mem_row _ _ _ _).mp mem |>.2
    · have mem := (row_right A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut _ _).mpr
        ⟨act,i,e,rfl,rfl,un,hn,eq⟩
      exact (A.q.graph.mem_row _ _ _ _).mp mem |>.2

structure Cell (A : Stage c F₀ F₁) (codec : Packed.Codec K) (s : State b)
    (z g : ℕ) (i : Fin b) (v w : Node) : Prop where
  active : bit (s.mem (word b g)) i = true ↔ ∃ value prices j x,
    A.pairData v w value prices j x
  image : ∀ value prices j x, A.pairData v w value prices j x →
    (∃ addr, Packed.slot codec addr 0 = word b z ∧ Packed.Enc codec s addr i value) ∧
    Cross.Filter.Prices s g i prices j x

theorem Cell.exact {i : Fin b} (image : Cell A codec s z g i v w) (hw : w ∈ A.q.graph.cols) :
    bit (Cross.Filter.packet s z g (planes r)) i = A.q.graph.dag.support v w := by
  apply Bool.eq_iff_iff.mpr
  rw [pair_iff hw]
  constructor
  · intro hit
    have live := (WMI.GX.Net.Lane.Support.live_iff _ _ i).mp ((Cross.Filter.fold_test i).mp hit).1
    obtain ⟨value,prices,j,x,elig⟩ := image.active.mp live.1
    obtain ⟨⟨addr,eq,enc⟩,price⟩ := image.image _ _ _ _ elig
    exact ⟨value,prices,j,x,elig,((Cross.Filter.from_field eq enc price).mp hit).2⟩
  · rintro ⟨value,prices,j,x,elig,hn,eq⟩
    obtain ⟨⟨addr,ptr,enc⟩,price⟩ := image.image _ _ _ _ elig
    exact (Cross.Filter.from_field ptr enc price).mpr
      ⟨image.active.mpr ⟨_,_,_,_,elig⟩,hn,eq⟩

def splitCalls (A : Stage c F₀ F₁) (caps : Budget) (lo : ℕ) : List Packet :=
  Search.walk id Packet.cost (forest (seedPlan A.q.graph.dag) (A.q.active lo)) [] caps (fun _ _ => [])

def splitRows (A : Stage c F₀ F₁) (caps : Budget) (lo : ℕ) : Seen :=
  Mask.queries (A.splitCalls caps lo)

theorem packed_cut (A : Stage c F₀ F₁) (caps : Budget) (lo : ℕ)
    (chunk : Node → ℕ) (lane : Node → Fin b)
    (text : Cross.Filter.command.span < 2^b)
    (h : Cross.Filter.Inputs s p (A.splitRows caps lo).length k a d z g da (planes r))
    (valid : ∀ x ∈ A.q.graph.dag.columns, chunk x < k)
    (cells : ∀ x ∈ A.q.graph.dag.columns, ∀ j, ∀ hj : j < (A.splitRows caps lo).length,
      let pos := chunk x*(A.splitRows caps lo).length+j
      Cell A codec s (z+pos*da) (g+pos*(1+2*planes r)) (lane x) (A.splitRows caps lo)[j] x) :
    let n := (A.splitRows caps lo).length
    let xs := A.splitCalls caps lo
    let graph := A.q.graph.dag
    ∃ t cpu rs, run (compile Cross.Filter.command) cpu (word b 0) s = some t ∧
      cpu ≤ Cross.Filter.cost b d n k (planes r) ∧
      rs.length = n*k ∧ bits rs ≤ k*b ∧
      t.reg 2 = word b (a+(Cross.encode rs).length) ∧ Lanes.Written t a (Cross.encode rs) ∧
      (∀ y : Word b, y.val < p → t.mem y = s.mem y) ∧
      interpret chunk lane graph.columns k rs xs = firstRows graph.columns graph.support [] xs ∧
      Search.commit caps (clip Search.total caps (lowerPass (lowBody graph) [] caps
        (interpret chunk lane graph.columns k rs xs))) =
        epoch caps graph (A.q.active lo) [] [] := by
  intro n xs graph
  rw [epoch_exact]
  have hx := Cross.Filter.cut chunk lane graph.columns graph.support caps
    (forest (seedPlan graph) (A.q.active lo)) (lowBody graph) [] [] graph.distinct text
    xs rfl h valid (by
      intro x hx j hj
      exact (cells x hx j hj).exact (List.mem_filter.mp hx).1)
  exact hx

end WMI.GX.Net.Priority.Stage

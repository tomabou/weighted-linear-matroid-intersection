import WMI.SearchStripeEmit

/-!
# One-dimensional target data certify every active lane

Source and target descriptions below are independent. Neither contains
any reference to the other list, field entries, or tightness. In
particular a slot with zero value and one with a nontight exchange use
the exact same scalar descriptor as any other live target.
-/
namespace WMI.Search.Stripe
open WMI.RAM WMI.Search.Splice WMI.Search.Cut WMI.GX.Bits WMI.GX.Net.Lane
open WMI.GX.Net
variable {l g m : ℕ} {xs : ℕ → Item} {rows : Node → ℕ}
variable {E K F₀ F₁ : Type} [Field K] {b r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : WMI.GX.Net.Priority.Stage c F₀ F₁}
variable {q a p fwd off d out fee n w k z : ℕ} {s t u : State b}
variable {side : Bool} {ids : ℕ → ℕ} {ys : List Packet} {f : Frozen} {C : Slots b}
variable {enc : K ≃ Fin q} {vs : Seen}

def token (A : Priority.Stage c F₀ F₁) (side : Bool) (z : E ⊕ Fin r) :=
  if side then serial (A.y ∘ A.state.b₁) (A.y z) else serial (A.x ∘ A.state.b₀) (A.x z)

def Eligible (A : Priority.Stage c F₀ F₁) (side : Bool) (x : Node) :=
  if side then ∃ j, x=.target true (A.p.tag (A.state.b₁ j)) ∧
    A.q.mask true (A.p.tag (A.state.b₁ j))=false
  else ∃ e, x=.target false (A.p.tag (.inl e)) ∧ ¬ matched A.state e ∧
    A.q.mask false (A.p.tag (.inl e))=false

def Caller (A : Priority.Stage c F₀ F₁) (side : Bool) (v : Node) :=
  if side then ∃ e, v=.source true (A.p.tag (.inl e)) ∧ ¬ matched A.state e
  else ∃ j, v=.source false (A.p.tag (A.state.b₀ j))

variable {v x : Node}

theorem Eligible.present (h : Eligible A side x) : x ∈ A.q.graph.cols := by
  cases side
  · obtain ⟨e,rfl,_⟩ := h
    exact A.p.col_left A.state A.q.hl e
  · obtain ⟨j,rfl,_⟩ := h
    exact A.p.col_right A.state A.q.labels j

omit [DecidableEq E] [DecidableEq K] in
theorem Eligible.pair (h : Eligible A side x) (g : Caller A side v) :
    ∃ value prices j price, A.pairData v x value prices j price := by
  cases side
  · obtain ⟨e,rfl,free,active⟩ := h
    obtain ⟨j,rfl⟩ := g
    exact ⟨_,_,j,_,.inl ⟨e,rfl,rfl,free,active,rfl,rfl,rfl⟩⟩
  · obtain ⟨j,rfl,active⟩ := h
    obtain ⟨e,rfl,free⟩ := g
    exact ⟨_,_,j,_,.inr ⟨e,rfl,rfl,free,active,rfl,rfl,rfl⟩⟩

structure Plan (A : Priority.Stage c F₀ F₁) (side : Bool) (C : Slots b)
    (n : ℕ) (xs : ℕ → Item) : Prop where
  size : ∀ x ∈ C.cols, C.key x<n
  roles : ∀ x ∈ C.cols, x=.target side (xs (C.key x)).label
  live : ∀ x ∈ C.cols, (xs (C.key x)).active=true
  valid : ∀ x ∈ C.cols, Eligible A side x
  inverse : ∀ j, j<n → (xs j).active=true → ∃ x ∈ C.cols, C.key x=j
  prices : ∀ x ∈ C.cols, ∀ z, x=.target side (A.p.tag z) →
    (xs (C.key x)).price=token A side z

theorem Tiled.get (data : Tiled s side d g w C.L n C.k xs)
    (hx : x ∈ C.cols) (size : C.key x<n) :
    Pair s side (d+2*C.key x) (xs (C.key x)) ∧
    Lane s (g+C.chunk x*(1+w)) (w+1) (C.lane x) (xs (C.key x)).code := by
  have bound := C.bounded _ hx
  unfold Slots.key at size ⊢
  obtain ⟨pair,lane⟩ := (data _ (C.limit _ hx)).1 (C.lane x).val (by omega)
  rw [show d+2*(C.chunk x*C.L+(C.lane x).val)=d+2*(C.chunk x*C.L)+2*(C.lane x).val by omega,
    show 1+w=w+1 by omega]
  exact ⟨pair,lane _ (by omega)⟩

omit [DecidableEq E] [DecidableEq K] in
theorem Plan.columns (plan : Plan A side C n xs)
    (data : Tiled s side d g w C.L n C.k xs) : Splice.columns C s d := by
  intro x hx
  obtain ⟨tag,label⟩ := (data.get hx (plan.size x hx)).1
  have first : (Splice.tag (.cross x)).1=kind side := by
    have he := plan.roles x hx
    rw [he];cases side <;> rfl
  have second : (Splice.tag (.cross x)).2=(xs (C.key x)).label :=
    congrArg Parser.label (plan.roles _ hx)
  rw [first,second]
  exact ⟨tag,label⟩

omit [DecidableEq E] [DecidableEq K] in
theorem Plan.padding (plan : Plan A side C n xs)
    (data : Tiled s side d g w C.L n C.k xs)
    (j : ℕ) (hj : j<C.k) (i : Fin b)
    (hit : bit (s.mem (word b (g+j*(1+w)))) i=true) : Inside C j i.val := by
  have row := data j hj
  rw [show 1+w=w+1 by omega] at hit
  have bound : i.val < min (n-j*C.L) C.L := by
    by_contra! he;rw [row.2 _ he] at hit;contradiction
  have bit0 := ((row.1 i.val bound).2 i (by omega)).2 0 (by omega)
  rw [Nat.add_zero,hit,Item.low] at bit0
  obtain ⟨x,hx,eq⟩ := plan.inverse (j*C.L+i.val) (by omega) bit0.symm
  unfold Slots.key at eq
  have small := C.bounded x hx
  have same : C.chunk x=j := by
    rcases lt_trichotomy (C.chunk x) j with le|e|ge
    · have := Nat.mul_le_mul_right C.L le;rw [Nat.succ_mul] at this;omega
    · exact e
    · have := Nat.mul_le_mul_right C.L ge;rw [Nat.succ_mul] at this;omega
  rw [same] at eq
  exact ⟨x,hx,same,by omega⟩

structure Broadcasts (A : Priority.Stage c F₀ F₁) (side : Bool) (s : State b)
    (a : ℕ) (vs : Seen) (rows : Node → ℕ) : Prop where
  valid : ∀ v ∈ vs, Caller A side v
  read : ∀ v ∈ vs, ∀ z, v=.source side (A.p.tag z) →
    ∀ i : Fin b, Lane s (a+rows v*planes r) (planes r) i (token A side z)

theorem Plan.operands (plan : Plan A side C n xs)
    (data : Tiled s side d g (planes r) C.L n C.k xs)
    (sources : Broadcasts A side s a vs rows) :
    Gather.Operands A C s a g side vs (Gather.rowID rows vs) := by
  refine ⟨fun x hx => (plan.valid x hx).present,plan.padding data,?_,?_,?_⟩
  · intro x hx v hv
    have hit := (data.get hx (plan.size _ hx)).2.2 0 (by omega)
    rw [Nat.add_zero,Item.low,plan.live _ hx] at hit
    exact ⟨fun _ => (plan.valid x hx).pair (sources.valid v hv),fun _ => hit⟩
  · intro x hx i hi value prices j price cell lane
    rw [Gather.rowID,dite_eq_left hi]
    have role := plan.roles _ hx
    have read := sources.read vs[i] (List.getElem_mem hi)
    rcases cell with ⟨e,src,rfl,_,_,rfl,rfl,rfl⟩ | ⟨e,src,rfl,_,_,rfl,rfl,rfl⟩
    · have eq : side=false := (Node.target.inj role).1.symm
      subst side;exact read _ src lane
    · have eq : side=true := (Node.target.inj role).1.symm
      subst side;exact read _ src lane
  · intro x hx v hv value prices j price cell
    have role := plan.roles _ hx
    have img : Lane s (g+C.chunk x*(1+planes r)+1) (planes r) (C.lane x)
        (xs (C.key x)).price := by
      have code := (data.get hx (plan.size _ hx)).2
      constructor
      · have le := code.1
        rw [Item.code,Nat.pow_succ] at le;omega
      intro i hi
      rw [Nat.add_assoc _ 1 i,code.2 _ (by omega),Item.high]
    rcases cell with ⟨e,rfl,rfl,_,_,rfl,rfl,rfl⟩ | ⟨e,rfl,rfl,_,_,rfl,rfl,rfl⟩
    · have eq : side=false := (Node.target.inj role).1.symm
      subst side
      rw [plan.prices _ hx (.inl e) rfl] at img
      exact img
    · have eq : side=true := (Node.target.inj role).1.symm
      subst side
      rw [plan.prices _ hx (A.state.b₁ j) rfl] at img
      exact img

end WMI.Search.Stripe

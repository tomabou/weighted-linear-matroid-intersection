import WMI.SearchShift

/-!
# Effective epoch execution

The implementation can discard the retired prefix, run its own capped
schedule, and compute every field required by the next boundary from
the reduced answer alone. The cursor is read back from the returned
stack and the active seed array, without a scan of any skipped root.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ lo cap : ℕ}
variable [DecidableEq E] [DecidableEq K] {es : List Event}

namespace Sheet
variable (q : Sheet p s x y Δ F₀ F₁)

def mask₀ (es : List Event) (v : F₀) :=
  let g := p.tag (q.v₀.free v)
  q.mask false g || decide (Event.expose false g ∈ es)

def mask₁ (es : List Event) (v : Fin r) :=
  let g := p.tag (q.v₁.basic v)
  q.mask true g || decide (Event.expose true g ∈ es)

theorem replay_marks {m : Frozen.Marks} {st : Seen}
    (play : q.graph.Plays [] ([],[]) (q.omissions lo ++ es) st m) :
    q.lane₀.marks m = q.mask₀ es ∧ q.lane₁.marks m = q.mask₁ es := by
  constructor
  · funext v
    change (q.mask false (p.tag (q.v₀.free v)) ||
      decide (q.graph.Was m (.target false (p.tag (q.v₀.free v))))) = _
    unfold mask₀
    apply congrArg (fun b => _ || b)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,play.target]
    simp only [List.mem_append,omissions,Frozen.dark_noexpose,false_or]
    simp [Frozen.Was]
  · funext v
    change (q.mask true (p.tag (q.v₁.basic v)) ||
      decide (q.graph.Was m (.target true (p.tag (q.v₁.basic v))))) = _
    unfold mask₁
    apply congrArg (fun b => _ || b)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,play.target]
    simp only [List.mem_append,omissions,Frozen.dark_noexpose,false_or]
    simp [Frozen.Was]

def nextCursor (lo : ℕ) (es : List Event) : ℕ :=
  match Stack.exchanges es with
  | none => 0
  | some ps =>
    match (Stack.back ps.reverse).reverse.head? with
    | none => 0
    | some root =>
      match (q.active lo).find? (fun a => decide (Stack.forget a.2 = root)) with
      | some a => a.1+1
      | none => 0

theorem nextCursor_eq {i z : Fin r} {ps : List Stack.Exchange}
    (le : lo ≤ i.val) (hi : s.b₀ i = .inr z)
    (parsed : Stack.exchanges es = some ps)
    (root : (Stack.back ps.reverse).reverse.head? = some (.source false (p.tag (.inr z)))) :
    q.nextCursor lo es = i.val+1 := by
  simp only [nextCursor,parsed,root,active_live]
  cases he : (q.live lo).find?
      (fun a => decide (Stack.forget a.2 = Node.source false (p.tag (.inr z)))) with
  | none =>
    have hx := List.find?_eq_none.mp he _ (q.live_iff.mpr ⟨i,z,le,hi,rfl⟩)
    simp [forgot] at hx
  | some a =>
    have ha := List.mem_of_find?_eq_some he
    obtain ⟨j,k,_,hj,rfl⟩ := q.live_iff.mp ha
    have hh := List.find?_some he
    simp only [forgot,decide_eq_true_eq,Node.source.injEq,true_and] at hh
    rw [q.slot_unique hi hj hh.symm]

end Sheet

namespace Stage
variable [DecidableEq F₀] [DecidableEq F₁] {a b : Stage c F₀ F₁}

theorem Commit.advance_cursor (h : a.Commit b cap es) (hr : 0 < r) (cur : a.q.Cursor lo) :
    let suffix := answer (a.liveEntry lo).tape
    let j := a.q.nextCursor lo suffix
    lo < j ∧ j ≤ r ∧ b.q.Cursor j ∧ ∀ side : Bool,
      quantity side (a.liveEntry lo).tape + b.potential j side ≤ a.potential lo side := by
  intro suffix j
  obtain ⟨ps,i,z,parsed,hi,head,removed⟩ := h.seed hr
  have run := a.exact.mp h.1
  obtain ⟨_,play⟩ := a.q.winning_play hr run h.2.1 parsed
  have fresh := play.live .nil (List.mem_reverse.mp (List.mem_of_mem_head? head))
  have le : lo ≤ i.val := by
    by_contra! lt
    apply fresh
    rw [(a.live_total hr cur h.1).2.2]
    apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨_,a.q.past_iff.mpr ⟨i,z,lt,hi,rfl⟩,?_⟩
    simp [Frozen.darkTriple,forgot]
  have parsed' : Stack.exchanges suffix = some ps := by
    rw [(a.live_total hr cur h.1).2.2,Stack.exchanges,Frozen.dark_read] at parsed
    exact parsed
  have eq : j = i.val+1 := a.q.nextCursor_eq le hi parsed' head
  rw [eq]
  refine ⟨by omega,i.isLt,?_,?_⟩
  · intro t k lt ht
    have ne : t ≠ i := by rintro rfl; exact removed _ ht
    exact h.dark hr ht (.inr (a.q.earlier_winner hr run h.2.1 parsed hi head (h.survive ht)
      (by omega)))
  · intro side
    have keep : b.wallet (i.val+1) side ⊆ a.wallet lo side :=
      fun _ hw => (h.remaining hr le hi fresh hw).1
    have disj : Disjoint (a.claims lo side).toFinset (b.wallet (i.val+1) side) := by
      refine Finset.disjoint_left.mpr ?_
      intro g hc hw
      exact (h.remaining hr le hi fresh hw).2 (a.claim_enter hr cur h.1 (List.mem_toFinset.mp hc))
    rw [←a.claim_length,← List.toFinset_card_of_nodup (a.claim_nodup hr cur side),
      potential,potential,← Finset.card_union_of_disjoint disj]
    exact Finset.card_le_card (Finset.union_subset (a.claim_wallet hr cur side) keep)

theorem Commit.execute (h : a.Commit b cap es) (hr : 0 < r) (cur : a.q.Cursor lo) :
    let e := a.liveEntry lo
    let out := answer e.tape
    let t := a.q.liveTop lo
    a.liveDispatch lo = some (e.accepted r a.q.labels.length,out) ∧
    (∃ ev ∈ out, cost ev = .win) ∧
    ∃ ps, Stack.exchanges out = some ps ∧
      let ms₀ := a.q.stream₀ ps
      let ms₁ := a.q.stream₁ ps
      let z₀ := a.q.v₀.applyLeft ms₀
      let z₁ := a.q.v₁.applyRight ms₁
      let xe := a.p.editedLeft a.state out a.x
      let ye := a.p.editedRight a.state out a.y
      b.q.v₀ = z₀ ∧ b.q.v₁ = z₁ ∧
      (a.q.lane₀.run t a.q.b₀ out).replay false ms₀ = some b.q.b₀ ∧
      (a.q.lane₁.run t a.q.b₁ out).replay true ms₁ = some b.q.b₁ ∧
      b.q.labels = a.q.labels ∧ b.q.fs₀ = a.q.fs₀ ∧ b.q.fs₁ = a.q.fs₁ ∧ b.q.cut = a.q.cut ∧
      b.q.top = t + out.length + 1 ∧
      b.q.mask = a.p.physical z₀ z₁ a.q.fs₀ (a.q.mask₀ out) (a.q.mask₁ out) ∧
      b.x = afterLeft a.state.b₀ z₀.basic xe ∧ b.y = afterRight a.state.b₀ z₀.basic ye ∧
      b.p = (a.p.editedPriority t out).completed a.q.labels a.state b.state ∧
      b.delta = a.delta ∧ b.state.deficit + 1 = a.state.deficit := by
  intro e out t
  obtain ⟨live,_,eq⟩ := a.live_total hr cur h.1
  refine ⟨live,(a.live_win hr cur h.1).mpr h.2.1,?_⟩
  change es = a.q.omissions lo ++ out at eq
  obtain ⟨_,_,ps,parsed,m,play,h₀,h₁,r₀,r₁,hl,hf,hg,hc,ht,hm,hx,hy,hp,hd,hk,_⟩ := h
  subst es
  rw [Stack.exchanges,Sheet.omissions,Frozen.dark_read] at parsed
  rw [(a.q.lanes_kept lo out).1] at r₀
  rw [(a.q.lanes_kept lo out).2] at r₁
  rw [List.length_append,← Nat.add_assoc,← a.q.liveTop_eq] at ht
  obtain ⟨m₀,m₁⟩ := a.q.replay_marks play
  rw [m₀,m₁] at hm
  rw [(a.q.prices_kept lo out).1] at hx
  rw [(a.q.prices_kept lo out).2] at hy
  rw [Sheet.updated,a.q.clocks_kept] at hp
  exact ⟨ps,parsed,h₀,h₁,r₀,r₁,hl,hf,hg,hc,ht,hm,hx,hy,hp,hd,hk⟩

variable [Fintype E]

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem Restart.execute (h : a.Restart b cap es) (hr : 0 < r) (cur : a.q.Cursor lo) :
    let e := a.liveEntry lo
    let out := answer e.tape
    let t := a.q.liveTop lo
    let xe := a.p.editedLeft a.state out a.x
    let ye := a.p.editedRight a.state out a.y
    let pe := a.p.editedPriority t out
    let dist := Dist.run (edges a.state xe ye a.q.labels) (Net.initial a.state) (Fintype.card (V E r))
    a.liveDispatch lo = some (e.accepted r a.q.labels.length,out) ∧
    (¬∃ ev ∈ out, cost ev = .win) ∧
    ∃ D : ℕ, 0 < D ∧ D < 5*r+1 ∧
      (∃ i k, a.state.b₁ i = .inr k ∧ dist (true,.inr k) = D) ∧
      (∀ i k, a.state.b₁ i = .inr k → D ≤ dist (true,.inr k)) ∧
      b.state = a.state ∧ b.delta = a.delta + D ∧
      b.p = pe.next a.q.labels dist (t + out.length) D ∧
      b.x = lowerPrice xe (fun z => dist (false,z)) D ∧
      b.y = raisePrice ye (fun z => dist (true,z)) D ∧
      b.q.v₀ = a.q.v₀ ∧ b.q.v₁ = a.q.v₁ ∧ b.q.labels = a.q.labels ∧
      b.q.fs₀ = a.q.fs₀ ∧ b.q.fs₁ = a.q.fs₁ ∧ b.q.cut = a.q.cut ∧
      b.q.top = 2*(a.q.labels.length + r) ∧
      b.q.b₀ = b.p.resetLeft a.q.v₀ b.x ∧ b.q.b₁ = b.p.resetRight a.q.v₁ b.y ∧
      b.q.mask = b.p.freshMask a.q.labels := by
  intro e out t xe ye pe dist
  obtain ⟨live,_,eq⟩ := a.live_total hr cur h.1
  refine ⟨live,fun hit => h.2.1 ((a.live_win hr cur h.1).mp hit),?_⟩
  change es = a.q.omissions lo ++ out at eq
  have data := h.2.2
  rw [eq] at data
  simp only [(a.q.prices_kept lo out).1,(a.q.prices_kept lo out).2,a.q.clocks_kept,
    List.length_append,← Nat.add_assoc,← a.q.liveTop_eq] at data
  exact data

end Stage
end WMI.GX.Net.Priority

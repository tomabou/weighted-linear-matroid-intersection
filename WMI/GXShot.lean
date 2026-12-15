import WMI.GXContinue

/-!
# Successful pivots consume two specific singleton labels

The right endpoint in the amortisation identity must be the singleton
that was *actually* removed, not simply one with the same price. We
track the final chunk of the accepted stack through its actual slot
addresses and surviving suffix permutation.
-/
namespace WMI.GX.Net.Priority
open Augment WMI.Search WMI.Search.Cut

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {p : Priority E r} {x y : Labels E r}
variable {k i : Fin r} {vs : List (V E r)} {ins outs : List E}
variable {v₀ z₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ z₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {fs₀ : List F₀} {fs₁ : List F₁}
variable [DecidableEq E] [DecidableEq F₀] [DecidableEq F₁]

theorem Segments.terminal_slot (p : Priority E r) (seq : Segments s x y k i vs ins outs)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁)
    (hc₀ : ∀ t, t ∈ fs₀) (hc₁ : ∀ t, t ∈ fs₁)
    (h : Unmoved s v₀ z₀ v₁ z₁ ((false,s.b₀ i)::vs)) (hn : ((false,s.b₀ i)::vs).Nodup) :
    let path := ((false,s.b₀ i)::vs).map (p.node s)
    ∃ j, s.b₁ j = .inr k ∧ ∀ l, (z₁.applyRight (p.projectRight v₁ fs₁ path)).basic j ≠ .inr l := by
  induction seq generalizing z₀ z₁ with
  | @done i j a ch ht =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address hb₀ hb₁
    have hv' := h.atFree₁ _ (by simp) v hv
    obtain ⟨_,hr⟩ := ch.heads (p:=p) (vs:=[]) hb₀ hb₁ hc₀ hc₁ hu hv
    unfold four at hr
    dsimp only
    rw [hr]
    refine ⟨j,ht,?_⟩
    change ∀ l, (z₁.swap j v).basic j ≠ .inr l
    simp [Layout.swap_basic,hv']
  | @more i j l a b vs ins outs ch hr hnxt tail ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address hb₀ hb₁
    obtain ⟨_,hq⟩ := ch.heads (p:=p) (vs:=(false,s.b₀ l)::vs) hb₀ hb₁ hc₀ hc₁ hu hv
    unfold four at hq
    dsimp only
    rw [hq]
    have hrem := Unmoved.advance (i:=i) (j:=j) (a:=a) (vs:=(false,s.b₀ l)::vs) h hn hu hv
    exact ih hrem hn.tail.tail.tail.tail

omit [DecidableEq E] [DecidableEq F₀] [DecidableEq F₁] in
theorem absent {D M : Matrix (Fin r) (E ⊕ Fin r) K}
    {L L' : Slots E r} {j : Fin r} (hd : Dictionary D L M)
    (survive : ∀ u v, L' u = .inr v → L u = .inr v)
    (old : L j = .inr k) (gone : L' j ≠ .inr k) : ¬∃ t, L' t = .inr k := by
  rintro ⟨t,ht⟩
  have hi : Function.Injective L := CommonBasis.injective ⟨hd.basis,hd.basis⟩
  obtain rfl := hi ((survive t k ht).trans old.symm)
  exact gone ht

/-- One objective change, with both root labels and the priced
dictionary snapshot immediately before completion. -/
structure Shot (c : Scale D₀ D₁) where
  atPath : WMI.Cost.Trace.Snapshot c
  after : c.At
  left : Fin r
  right : Fin r
  enter : List E
  leave : List E
  startL : ∃ i, atPath.state.b₀ i = .inr left
  startR : ∃ i, atPath.state.b₁ i = .inr right
  goneL : ¬∃ i, after.b₀ i = .inr left
  goneR : ¬∃ i, after.b₁ i = .inr right
  keepL : ∀ i k, after.b₀ i = .inr k → atPath.state.b₀ i = .inr k
  keepR : ∀ i k, after.b₁ i = .inr k → atPath.state.b₁ i = .inr k
  decrease : after.deficit + 1 = atPath.state.deficit
  tight : WMI.Cost.Trace.Tight c.w atPath.x atPath.y (.inr left) (.inr right) enter leave
  change : total (Sum.elim c.w (fun _ => 0)) after.b₀ -
      total (Sum.elim c.w (fun _ => 0)) atPath.state.b₀ =
      (enter.map c.w).sum - (leave.map c.w).sum

namespace Stage
variable [DecidableEq K] {a b : Stage c F₀ F₁} {cap : ℕ} {es : List Event}

theorem Commit.shot (h : a.Commit b cap es) (hr : 0 < r) :
    ∃ shot : Shot c, shot.atPath.state = a.state ∧ shot.after = b.state ∧
      shot.atPath.Δ = a.delta ∧ ∃ ps, Stack.exchanges es = some ps ∧
      (Stack.back ps.reverse).length = shot.enter.length * 4 := by
  obtain ⟨exec,hit,ps,parsed,m,play,hz₀,hz₁,_,_,_,_,_,_,_,_,_,_,_,_,deficit,_⟩ := h
  have run := a.exact.mp exec
  obtain ⟨ps',parsed',i,z,k,vs,ins,outs,hi,hvs,seq,chain,_,len,_⟩ :=
    doubling_moves a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr
      a.q.grid.left a.q.grid.right a.q.hc₀ a.q.hc₁ run hit
  obtain rfl := Option.some.inj (parsed'.symm.trans parsed)
  have h₀ := (a.q.begin₀.run play (a.q.admissible₀ hr run)).epoch
  have h₁ := (a.q.begin₁.run play (a.q.admissible₁ hr run)).epoch
  have q₀ := h₀.1.plan
  have q₁ := h₁.1.plan
  change (a.q.after₀ es).Plan (a.p.projectLeft a.q.v₀ a.q.fs₀ (Stack.back ps'.reverse).reverse) at q₀
  change (a.q.after₁ es).Plan (a.p.projectRight a.q.v₁ a.q.fs₁ (Stack.back ps'.reverse).reverse) at q₁
  rw [←hvs] at q₀ q₁
  have tight := (seq.refresh a.q.grid (a.q.edit hr run) h₀.2 h₁.2 a.q.hc₀ a.q.hc₁ q₀ q₁).tight
    (a.q.priced hr run)
  rw [hi] at tight
  have nd : (Stack.back ps'.reverse).Nodup := by
    obtain ⟨ps'',he,_,_,_,nd,_⟩ :=
      doubling_route a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr run hit
    obtain rfl := Option.some.inj (he.symm.trans parsed)
    exact nd
  have hn : ((false,a.state.b₀ i)::vs).Nodup := by
    apply List.Nodup.of_map (a.p.node a.state)
    rwa [hvs,List.nodup_reverse]
  have hx : Unmoved a.state a.q.v₀ a.q.v₀ a.q.v₁ a.q.v₁ ((false,a.state.b₀ i)::vs) :=
    ⟨⟨fun _ _ _ => by rw [a.q.grid.left],fun _ _ _ => by rw [a.q.grid.right]⟩,
      fun _ _ _ e => e,fun _ _ _ e => e⟩
  obtain ⟨j,hj,gone⟩ := seq.terminal_slot a.p a.q.grid.left a.q.grid.right a.q.hc₀ a.q.hc₁ hx hn
  rw [hvs] at gone
  have hL : ∀ l v, b.state.b₀ l = .inr v → a.state.b₀ l = .inr v := by
    rw [←b.q.grid.left,hz₀]; exact fun _ _ hv => chain.left_single hv
  have hR : ∀ l v, b.state.b₁ l = .inr v → a.state.b₁ l = .inr v := by
    rw [←b.q.grid.right,hz₁]; exact fun _ _ hv => chain.right_single hv
  have lzero : b.state.b₀ i ≠ .inr z := by rw [←b.q.grid.left,hz₀]; exact chain.filled z
  have rzero : b.state.b₁ j ≠ .inr k := by rw [←b.q.grid.right,hz₁]; exact gone k
  let snap : WMI.Cost.Trace.Snapshot c := ⟨a.state,_,_,_,a.q.priced hr run⟩
  have gain := chain.weight hi c.w
  rw [List.length_reverse] at len
  refine ⟨⟨snap,b.state,z,k,ins,outs,⟨i,hi⟩,⟨j,hj⟩,absent a.state.left hL hi lzero,
    absent a.state.right hR hj rzero,hL,hR,deficit,tight,?_⟩,rfl,rfl,rfl,ps',parsed,len⟩
  rw [←b.q.grid.left,hz₀]
  exact gain

end Stage
end WMI.GX.Net.Priority

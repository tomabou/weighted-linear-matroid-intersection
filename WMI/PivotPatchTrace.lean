import WMI.GXShot
import WMI.SearchStackLaunch

/-!
# The raw winning stack is a duplicate-free signed key patch

Every group of four stack entries denotes one left and one right pivot.
Reading only the first pair gives all changes of *left membership*.
This also detects retirement of the left singleton, whose priority but
not price changes.  No row scan or old-membership array is required.
-/
namespace WMI.GX.Net.Priority
open Augment WMI.Search WMI.Search.Cut

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {p : Priority E r} {x y : Labels E r}
variable {k i : Fin r} {vs : List (V E r)} {ins outs : List E}
variable {v₀ z₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ z₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {fs₀ : List F₀} {fs₁ : List F₁}

namespace Patch

def owns (L : Slots E r) (x : E ⊕ Fin r) := ∃ i, L i=x

def changes (L R : Slots E r) (side : Bool) (x : E ⊕ Fin r) :=
  if side then ¬owns L x ∧ owns R x else owns L x ∧ ¬owns R x

inductive Chunks (p : Priority E r) : Seen → List (V E r) → Prop
  | nil : Chunks p [] []
  | step {us ds} (x : E ⊕ Fin r) (y : E) (a b : Node) (rest : Chunks p us ds) :
      Chunks p (.source false (p.tag x):: .target false (p.tag (.inl y))::a::b::us)
        ((false,x)::(true,.inl y)::ds)

structure Trace [DecidableEq E] (p : Priority E r) (s : c.At) (L R : Slots E r) (vs ds : List (V E r)) : Prop where
  raw : Chunks p (vs.map (p.node s)) ds
  distinct : (ds.map Prod.snd).Nodup
  sub : ∀ x ∈ ds.map Prod.snd, (false,x) ∈ vs
  spec : ∀ side x, (side,x) ∈ ds ↔ changes L R side x

variable [DecidableEq E] [DecidableEq F₀]

omit [DecidableEq E] in
private theorem swap_test (z : Layout (E ⊕ Fin r) F₀ K r) (i : Fin r) (u : F₀) :
    ¬ owns z.basic (z.free u) ∧ ¬ owns (z.swap i u).basic (z.basic i) ∧
    owns (z.swap i u).basic (z.free u) ∧
    ∀ x, x ≠ z.basic i → x ≠ z.free u → (owns (z.swap i u).basic x ↔ owns z.basic x) := by
  rw [Layout.swap_basic]
  refine ⟨fun ⟨j,h⟩ => z.disjoint j u h,?_,⟨i,by simp⟩,?_⟩
  · rintro ⟨j,h⟩
    by_cases hh : j=i
    · subst j;rw [Function.update_self] at h; exact z.disjoint i u h.symm
    · rw [Function.update_of_ne hh] at h
      exact hh (Sum.inl.inj (z.labels.injective h))
  · intro x hx hy
    constructor
    · rintro ⟨j,h⟩
      by_cases hh : j=i
      · subst j;rw [Function.update_self] at h;exact False.elim (hy h.symm)
      · exact ⟨j,by rwa [Function.update_of_ne hh] at h⟩
    · rintro ⟨j,h⟩
      exact ⟨j,by rw [Function.update_of_ne (show j≠i by rintro rfl; exact hx h.symm),h]⟩

omit [DecidableEq F₀] in
theorem Trace.nil (p : Priority E r) (s : c.At) (L : Slots E r) : Trace p s L L [] [] := by
  refine ⟨.nil,by simp,by simp,?_⟩
  intro side x
  cases side <;> simp [changes]

theorem Trace.add {u : F₀} {y : E} {t : Slots E r} {ds : List (V E r)}
    (p : Priority E r) (s : c.At) (z : Layout (E ⊕ Fin r) F₀ K r) (i j : Fin r)
    (first : z.basic i=s.b₀ i) (actual : z.free u=.inl y)
    (fresh : ¬matched s y) (nd : (four s i j y vs).Nodup)
    (rest : Trace p s (z.swap i u).basic t vs ds) :
    Trace p s z.basic t (four s i j y vs) ((false,s.b₀ i)::(true,.inl y)::ds) := by
  obtain ⟨no1,nxt⟩ := List.nodup_cons.mp nd
  have no2 := (List.nodup_cons.mp nxt).1
  have firstNot : s.b₀ i ∉ ds.map Prod.snd :=
    fun h => no1 (by simp [rest.sub _ h])
  have nextNot : (Sum.inl y : E ⊕ Fin r) ∉ ds.map Prod.snd :=
    fun h => no2 (by simp [rest.sub _ h])
  have ne : s.b₀ i ≠ .inl y := first ▸ actual ▸ z.disjoint i u
  refine ⟨?_,?_,?_,?_⟩
  · have r₁ : p.node s (false,s.b₀ i) = .source false (p.tag (s.b₀ i)) := p.basic_left _ _
    have r₂ : p.node s (false,.inl y) = .target false (p.tag (.inl y)) := by simp [node,fresh]
    simp only [four,List.map_cons,r₁,r₂]
    exact .step _ _ _ _ rest.raw
  · simp only [List.map_cons,List.nodup_cons,List.mem_cons]
    exact ⟨not_or.mpr ⟨ne,firstNot⟩,nextNot,rest.distinct⟩
  · intro x h
    simp only [List.map_cons,List.mem_cons] at h
    rcases h with rfl|rfl|h
    · simp [four]
    · simp [four]
    · simp [four,rest.sub _ h]
  · obtain ⟨hfree,hgone,hnew,same⟩ := swap_test z i u
    simp only [first,actual] at hfree hgone hnew same
    have old : owns z.basic (s.b₀ i) := ⟨i,first⟩
    have avoid (b : Bool) (w : E ⊕ Fin r) (h : w ∉ ds.map Prod.snd) :
        ¬changes (z.swap i u).basic t b w :=
      fun e => h (List.mem_map.mpr ⟨(b,w),(rest.spec b w).mpr e,rfl⟩)
    have gone : ¬ owns t (s.b₀ i) := fun H => avoid true _ firstNot ⟨hgone,H⟩
    have ins : owns t (.inl y) := by
      by_contra h;exact avoid false _ nextNot ⟨hnew,h⟩
    intro side w
    simp only [List.mem_cons,Prod.mk.injEq,rest.spec]
    by_cases h : w = s.b₀ i
    · subst w
      cases side <;> simp [changes,ne,old,hgone,gone]
    by_cases q : w = .inl y
    · subst w
      cases side <;> simp [changes,ne.symm,hfree,hnew,ins]
    · simp [changes,h,q,same w h q]

end Patch

variable [DecidableEq E] [DecidableEq F₀] [DecidableEq F₁]
theorem Segments.operations (p : Priority E r) (seq : Segments s x y k i vs ins outs)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁)
    (hc₀ : ∀ t, t ∈ fs₀) (hc₁ : ∀ t, t ∈ fs₁)
    (h : Unmoved s v₀ z₀ v₁ z₁ ((false,s.b₀ i)::vs)) (hn : ((false,s.b₀ i)::vs).Nodup) :
    let path := (false,s.b₀ i)::vs
    let new := z₀.applyLeft (p.projectLeft v₀ fs₀ (path.map (p.node s)))
    ∃ ds, Patch.Trace p s z₀.basic new.basic path ds := by
  induction seq generalizing z₀ z₁ with
  | @done i j a ch ht =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address hb₀ hb₁
    obtain ⟨hq,_⟩ := ch.heads (p:=p) (vs:=[]) hb₀ hb₁ hc₀ hc₁ hu hv
    unfold four at hq
    have first : z₀.basic i = s.b₀ i := (h.atBasis.left _ (by simp) i).mpr rfl
    dsimp only
    rw [hq]
    exact ⟨_,Patch.Trace.add p s z₀ i j first (h.atFree₀ _ (by simp) u hu)
      ch.free hn (.nil p s _)⟩
  | @more i j l a b vs ins outs ch hr hnxt tail ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address hb₀ hb₁
    obtain ⟨hq,_⟩ := ch.heads (p:=p) (vs:=(false,s.b₀ l)::vs) hb₀ hb₁ hc₀ hc₁ hu hv
    unfold four at hq
    have hrem := Unmoved.advance (i:=i) (j:=j) (a:=a) (vs:=(false,s.b₀ l)::vs) h hn hu hv
    obtain ⟨ds,rec₁⟩ := ih hrem hn.tail.tail.tail.tail
    have first : z₀.basic i = s.b₀ i := (h.atBasis.left _ (by simp) i).mpr rfl
    dsimp only
    rw [hq]
    exact ⟨_,Patch.Trace.add p s z₀ i j first (h.atFree₀ _ (by simp) u hu)
      ch.free hn rec₁⟩

namespace Stage
variable [DecidableEq K] {a b : Stage c F₀ F₁} {cap lo : ℕ} {es : List Event}

theorem Commit.changes (h : a.Commit b cap es) (hr : 0<r) (cur : a.q.Cursor lo) :
    let live := answer (a.liveEntry lo).tape
    ∃ path ds, Stack.read [] live = .won path ∧ Patch.Chunks a.p path.reverse ds ∧
      (ds.map Prod.snd).Nodup ∧
      ∀ side x, (side,x) ∈ ds ↔ Patch.changes a.state.b₀ b.state.b₀ side x := by
  intro live
  obtain ⟨exec,hit,ps,parsed,m,play,hz₀,_⟩ := h
  have run := a.exact.mp exec
  obtain ⟨ps',parsed',i,z,k,vs,ins,outs,hi,hvs,seq,_⟩ :=
    doubling_moves a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr
      a.q.grid.left a.q.grid.right a.q.hc₀ a.q.hc₁ run hit
  obtain rfl := Option.some.inj (parsed'.symm.trans parsed)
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
  obtain ⟨ds,t⟩ := seq.operations a.p a.q.grid.left a.q.grid.right a.q.hc₀ a.q.hc₁ hx hn
  have actual : Stack.exchanges live = some ps' := by
    rw [(a.live_total hr cur exec).2.2,Stack.exchanges,Frozen.dark_read] at parsed'
    exact parsed'
  refine ⟨_,ds,Parser.read_exchanges actual,?_,t.distinct,?_⟩
  · rw [←hvs];exact t.raw
  · rw [←b.q.grid.left,hz₀,a.q.grid.left.symm]
    have H := t.spec
    rw [hvs] at H
    exact H

end Stage
end WMI.GX.Net.Priority

import WMI.GXMoves

/-!
# Capped DFS followed by actual table replay

Rescanning a frozen network yields prices at epoch entry, not the
prices after the failed calls preceding a win. The two chosen sources
on each hop have unedited keys by the live-stack invariant. Their
two tight pivots therefore recover the *current* price equalities
without assuming the target masks were reset.
-/
namespace WMI.GX.Net.Priority
open Augment WMI.Search
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {p : Priority E r} {x y x' y' : Labels E r}
variable {k i j : Fin r} {a : E} {vs : List (V E r)} {ins outs : List E}
variable {v₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {u : F₀} {v : F₁} {fs₀ : List F₀} {fs₁ : List F₁}
variable {b₀ d₀ : Table (Fin r) F₀ K} {b₁ d₁ : Table F₁ (Fin r) K}
variable {row₀ : Fin r → List F₀} {row₁ : F₁ → List (Fin r)}
variable {used₀ : F₀ → Bool} {used₁ : Fin r → Bool}

variable (g : AtGrids s x y v₀ v₁ b₀ b₁) (g' : AtGrids s x' y' v₀ v₁ d₀ d₁)
    (f₀ : b₀.Frozen d₀ row₀ used₀) (f₁ : b₁.Frozen d₁ row₁ used₁)
include g g' f₀ f₁

theorem Chunk.refresh (ch : Chunk s x y i j a)
    (hu : v₀.free u = .inl a) (hv : v₁.free v = .inl a)
    (h₀ : d₀.Chosen i u) (h₁ : d₁.Chosen v j) : Chunk s x' y' i j a := by
  have hx := h₀.tight.2
  have hy := h₁.tight.2
  rw [g'.key₀,g'.left,g'.free₀ _ _ hu] at hx
  rw [g'.free₁ _ _ hv,g'.key₁,g'.right] at hy
  have he : x' (s.b₀ i) = x (s.b₀ i) := by
    rw [←g.left,←g'.key₀,←g.key₀,f₀.source _ h₀.live]
  have hf : -y' (.inl a) = -y (.inl a) := by
    rw [←g'.free₁ _ _ hv,←g.free₁ _ _ hv,f₁.source _ h₁.live]
  have := ch.hx
  have := ch.ha
  exact ⟨ch.free,ch.left,ch.right,hx,by omega,by omega⟩

variable [DecidableEq E]
variable (hc₀ : ∀ t, t ∈ fs₀) (hc₁ : ∀ t, t ∈ fs₁)
include hc₀ hc₁

theorem Segments.refresh (seq : Segments s x y k i vs ins outs)
    (q₀ : d₀.Plan (p.projectLeft v₀ fs₀ (((false,s.b₀ i)::vs).map (p.node s))))
    (q₁ : d₁.Plan (p.projectRight v₁ fs₁ (((false,s.b₀ i)::vs).map (p.node s)))) :
    Segments s x' y' k i vs ins outs := by
  induction seq with
  | @done i j a ch ht =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address g.left g.right
    obtain ⟨hl,hr⟩ := ch.heads (p:=p) (vs:=[]) g.left g.right hc₀ hc₁ hu hv
    unfold four at hl hr
    rw [hl] at q₀
    rw [hr] at q₁
    exact .done (ch.refresh g g' f₀ f₁ hu hv (q₀.1 _ List.mem_cons_self)
      (q₁.1 _ List.mem_cons_self)) ht
  | @more i j l a b vs ins outs ch hr hnxt tail ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address g.left g.right
    obtain ⟨hl,hq⟩ := ch.heads (p:=p) (vs:=(false,s.b₀ l)::vs) g.left g.right hc₀ hc₁ hu hv
    unfold four at hl hq
    rw [hl] at q₀
    rw [hq] at q₁
    apply Segments.more (ch.refresh g g' f₀ f₁ hu hv (q₀.1 _ List.mem_cons_self)
      (q₁.1 _ List.mem_cons_self)) hr hnxt
    exact ih ⟨fun m hm => q₀.1 _ (List.mem_cons_of_mem _ hm),(List.pairwise_cons.mp q₀.2).2⟩
      ⟨fun m hm => q₁.1 _ (List.mem_cons_of_mem _ hm),(List.pairwise_cons.mp q₁.2).2⟩


variable [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {Δ : ℕ} {labels : List E}

/-- Both pivot streams are computed from the accepted events. The
assumptions are pre-replay invariants at epoch entry and at the end
of the failed edits. In particular neither the path labels nor the
updated matching, matrices, prices or objective gain are supplied. -/
theorem doubling_complete {cap : ℕ} {events : List Event} {ps : List Stack.Exchange}
    (hp : Prices c s x y Δ) (hp' : Prices c s x' y' Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ) (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))
    (hit : ∃ e ∈ events, cost e = .win)
    (parsed : Stack.exchanges events = some ps)
    (live₀ : d₀.Front (p.projectLeft v₀ fs₀ (Stack.back ps.reverse).reverse) used₀)
    (live₁ : d₁.Front (p.projectRight v₁ fs₁ (Stack.back ps.reverse).reverse) used₁) :
    let path := (Stack.back ps.reverse).reverse
    let ms₀ := p.projectLeft v₀ fs₀ path
    let ms₁ := p.projectRight v₁ fs₁ path
    let z₀ := v₀.applyLeft ms₀
    let z₁ := v₁.applyRight ms₁
    let x'' := afterLeft s.b₀ z₀.basic x'
    let y'' := afterRight s.b₀ z₀.basic y'
    ∃ u : c.At, ∃ t₀ t₁, d₀.replay false ms₀ = some t₀ ∧ d₁.replay true ms₁ = some t₁ ∧
      AtGrids u x'' y'' z₀ z₁ t₀ t₁ ∧ t₀.Front [] used₀ ∧ t₁.Front [] used₁ ∧
      (∀ j, d₀.Dark j → t₀.Dark j) ∧ (∀ j, d₁.Dark j → t₁.Dark j) ∧
      u.deficit + 1 = s.deficit ∧ Prices c u x'' y'' Δ ∧
      ∃ (i z k : Fin r) (ins outs : List E),
        s.b₀ i = .inr z ∧
        Chain s.b₀ s.b₁ i z₀.basic z₁.basic ins outs ∧
        WMI.Cost.Trace.Tight c.w x' y' (.inr z) (.inr k) ins outs ∧
        path.length = ins.length * 4 ∧ outs.length + 1 = ins.length ∧
        total (Sum.elim c.w (fun _ => 0)) u.b₀ - total (Sum.elim c.w (fun _ => 0)) s.b₀ =
          (ins.map c.w).sum - (outs.map c.w).sum := by
  obtain ⟨ps',he,i,z,k,xs,ins,outs,hi,eq,seq,q,_,len,len'⟩ :=
    doubling_moves hp ht hl mask cut hr g.left g.right hc₀ hc₁ result hit
  obtain rfl := Option.some.inj (he.symm.trans parsed)
  have q₀ := live₀.plan
  have q₁ := live₁.plan
  rw [←eq] at q₀ q₁
  have seg := seq.refresh g g' f₀ f₁ hc₀ hc₁ q₀ q₁
  have tight := seg.tight hp'
  rw [hi] at tight
  obtain ⟨u,t₀,t₁,e₀,e₁,g'',h₀,h₁,dark₀,dark₁,deficit,hp'',gain⟩ :=
    g'.complete hp' hi live₀ live₁ q tight
  exact ⟨u,t₀,t₁,e₀,e₁,g'',h₀,h₁,dark₀,dark₁,deficit,hp'',i,z,k,ins,outs,
    hi,q,tight,len,len',gain⟩

end WMI.GX.Net.Priority

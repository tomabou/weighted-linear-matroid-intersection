import WMI.GXMask
import WMI.SearchPromote
import WMI.GXDark

/-!
# Closing a successful epoch under the same input invariant

The next sheet uses the concrete post-pivot dictionaries, unchanged
slot inventories and the transported physical mask. It may immediately
serve as input to the same capped search. The priority clock uses
one tick per transcript event and a final tick for all path exchanges.
-/
namespace WMI.GX.Net.Priority.Sheet
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s u : c.At}
variable {x y x' y' : Labels E r} {p : Priority E r} {Δ : ℕ}
variable {z₀ : Layout (E ⊕ Fin r) F₀ K r} {z₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {t₀ : Table (Fin r) F₀ K} {t₁ : Table F₁ (Fin r) K}
variable {used₀ : F₀ → Bool} {used₁ : Fin r → Bool} {es : List Event}
variable (q : Sheet p s x y Δ F₀ F₁)

def Bounded : Prop := ∀ i z, p.t i (p.tag z) ≤ q.top

variable [DecidableEq E]

def updated (es : List Event) (u : c.At) :=
  (p.editedPriority q.top es).completed q.labels s u

theorem updated_bounded (h : q.Bounded) (es : List Event) (u : c.At) (i : Bool) (z : E ⊕ Fin r) :
    (q.updated es u).t i ((q.updated es u).tag z) ≤ q.top + es.length + 1 :=
  completed_bound _ q.hl _ _ (fun i z => edit_bound p _ es i (p.tag z) (h i z)) i z

variable [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]

theorem renew {cap : ℕ} (hr : 0 < r) (run : q.phase cap es) (bound : q.Bounded)
    (g : AtGrids u x' y' z₀ z₁ t₀ t₁) (hp : Prices c u x' y' Δ)
    (c₀ : q.clock₀ es t₀ used₀ z₀) (c₁ : q.clock₁ es t₁ used₁ z₁)
    (hf₀ : t₀.Front [] used₀) (hf₁ : t₁.Front [] used₁)
    (hs₀ : ∀ i k, z₀.basic i = .inr k → q.v₀.basic i = .inr k)
    (hs₁ : ∀ i k, z₁.basic i = .inr k → q.v₁.basic i = .inr k) :
    ∃ q' : Sheet (q.updated es u) u x' y' Δ F₀ F₁, q'.Bounded ∧
      q'.v₀ = z₀ ∧ q'.v₁ = z₁ ∧ q'.b₀ = t₀ ∧ q'.b₁ = t₁ ∧
      q'.labels = q.labels ∧ q'.fs₀ = q.fs₀ ∧ q'.fs₁ = q.fs₁ ∧ q'.cut = q.cut ∧
      q'.top = q.top + es.length + 1 ∧ q'.mask = p.physical z₀ z₁ q.fs₀ used₀ used₁ := by
  obtain ⟨h,ht⟩ := q.promoted hr run g c₀ c₁ hs₁ hf₀.valid hf₁.valid
  have hx := q.updated_bounded bound es u
  let new := p.physical z₀ z₁ q.fs₀ used₀ used₁
  have hm₀ : (fun j => new false (p.tag (z₀.free j))) = used₀ :=
    funext (physical₀ p q.hc₀)
  have hm₁ : (fun i => new true (p.tag (z₁.basic i))) = used₁ :=
    funext (physical₁ p)
  have q₀ (k : F₀) : (t₀.tgt k).t ≤ q.top + es.length + 1 := by
    rw [q.free_level g c₀]
    exact hx false (z₀.free k)
  have q₁ (i : Fin r) : (t₁.tgt i).t ≤ q.top + es.length + 1 := by
    rw [h.key₁]
    exact hx true (z₁.basic i)
  have a₀ : t₀.Front [] (fun j => new false (p.tag (z₀.free j))) := hm₀.symm ▸ hf₀
  have a₁ : t₁.Front [] (fun i => new true (p.tag (z₁.basic i))) := hm₁.symm ▸ hf₁
  have shadow (j : F₀) (k : Fin r) (hj : z₀.free j = .inr k) :
      new false (p.tag (z₀.free j)) = true :=
    (congrFun hm₀ j).trans (q.carried_shadow c₀ j k hj)
  have right (j : F₁) (e : E) (hj : z₁.free j = .inl e) :
      (t₁.src j).t = (q.updated es u).t true (p.tag (z₁.free j)) := by
    rw [hj]; exact h.free₁ j e hj
  let next : Sheet (q.updated es u) u x' y' Δ F₀ F₁ :=
    ⟨z₀,z₁,t₀,t₁,g,hp,ht,q.labels,q.hl,q.fs₀,q.fs₁,q.hc₀,q.hc₁,q.cut,
      q.top + es.length + 1,new,q₀,q₁,h.key₀,h.key₁,q.free_level g c₀,right,a₀,a₁,
      shadow,q.carried_root c₀ hs₀,q.carried_left g c₀ c₁,q.carried_right g c₀ c₁⟩
  exact ⟨next,hx,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem advance {cap : ℕ} (hr : 0 < r) (run : q.phase cap es) (bound : q.Bounded)
    (hit : ∃ e ∈ es, cost e = .win) :
    ∃ ps, Stack.exchanges es = some ps ∧
      let ms₀ := q.stream₀ ps
      let ms₁ := q.stream₁ ps
      let z₀ := q.v₀.applyLeft ms₀
      let z₁ := q.v₁.applyRight ms₁
      let xe := p.editedLeft s es x
      let ye := p.editedRight s es y
      let x'' := afterLeft s.b₀ z₀.basic xe
      let y'' := afterRight s.b₀ z₀.basic ye
      ∃ u : c.At, ∃ q' : Sheet (q.updated es u) u x'' y'' Δ F₀ F₁, ∃ m,
        q.graph.Plays [] ([],[]) es (Stack.back ps.reverse) m ∧ q'.Bounded ∧
        q'.v₀ = z₀ ∧ q'.v₁ = z₁ ∧
        (q.after₀ es).replay false ms₀ = some q'.b₀ ∧
        (q.after₁ es).replay true ms₁ = some q'.b₁ ∧
        q'.labels = q.labels ∧ q'.fs₀ = q.fs₀ ∧ q'.fs₁ = q.fs₁ ∧ q'.cut = q.cut ∧
        q'.top = q.top + es.length + 1 ∧
        q'.mask = p.physical z₀ z₁ q.fs₀ (q.lane₀.marks m) (q.lane₁.marks m) ∧
        u.deficit + 1 = s.deficit ∧
        ∃ (i z k : Fin r) (ins outs : List E),
          s.b₀ i = .inr z ∧
          Chain s.b₀ s.b₁ i z₀.basic z₁.basic ins outs ∧
          WMI.Cost.Trace.Tight c.w xe ye (.inr z) (.inr k) ins outs ∧
          (Stack.back ps.reverse).reverse.length = ins.length * 4 ∧ outs.length + 1 = ins.length ∧
          total (Sum.elim c.w (fun _ => 0)) u.b₀ - total (Sum.elim c.w (fun _ => 0)) s.b₀ =
            (ins.map c.w).sum - (outs.map c.w).sum := by
  obtain ⟨ps,parsed,u,t₀,t₁,m,play,done₀,done₁,g,hf₀,hf₁,_,_,deficit,hp,
    i,z,k,ins,outs,hi,chain,tight,len,len',gain⟩ := q.success hr run hit
  have c₀ := q.clock_left hr run hit parsed play done₀
  have c₁ := q.clock_right hr run hit parsed play done₁
  obtain ⟨q',hb,hz₀,hz₁,ht₀,ht₁,hl,hs₀,hs₁,hcut,htop,hm⟩ :=
    q.renew hr run bound g hp c₀ c₁ hf₀ hf₁
      (fun _ _ hx => by rw [q.grid.left]; exact chain.left_single hx)
      (fun _ _ hx => by rw [q.grid.right]; exact chain.right_single hx)
  rw [←ht₀] at done₀
  rw [←ht₁] at done₁
  exact ⟨ps,parsed,u,q',m,play,hb,hz₀,hz₁,done₀,done₁,hl,hs₀,hs₁,hcut,htop,hm,
    deficit,i,z,k,ins,outs,hi,chain,tight,len,len',gain⟩

end WMI.GX.Net.Priority.Sheet

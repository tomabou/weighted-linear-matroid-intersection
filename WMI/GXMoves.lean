import WMI.GXComplete
import WMI.SearchHops
import WMI.SearchLayout

/-!
# Compiling the successful stack to concrete pivot addresses

The projection reads adjacent source/target cells of the accepted stack,
in forward order. Slot addresses come from the *frozen* permutation. The
proof that these are still correct after all preceding swaps uses the
strict decrease of the underlying path; it is not an input assumption.
-/
namespace WMI.GX.Net.Priority
open Augment WMI.Search

variable {S T E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {p : Priority E r} {x y : Labels E r}
variable {k i j : Fin r} {a : E} {vs : List (V E r)} {ins outs : List E}
variable {v₀ z₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ z₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {u : F₀} {v : F₁}

def lookupSlot (domain : List S) (tag : S → ℕ) (key : ℕ) :=
  domain.find? (fun i => decide (tag i = key))

theorem lookupSlot_hit {domain : List S} {tag : S → ℕ} (cover : ∀ i, i ∈ domain)
    (inj : Function.Injective tag) (i : S) : lookupSlot domain tag (tag i) = some i := by
  unfold lookupSlot
  cases he : domain.find? (fun j => decide (tag j = tag i)) with
  | none => exact False.elim (List.find?_eq_none.mp he i (cover i) (by simp))
  | some j =>
    have hh : tag j = tag i := by simpa using List.find?_some he
    rw [inj hh]

def moves (p : Priority E r) (side : Bool) (ss : List S) (ts : List T)
    (sg : S → ℕ) (tg : T → ℕ) : List Node → List (Table.Move S T)
  | .source i g :: .target j h :: more =>
    let tail := p.moves side ss ts sg tg more
    if i = side ∧ j = side then
      match lookupSlot ss sg g, lookupSlot ts tg h with
      | some a,some b => ⟨a,b,p.t (!side) g + 1⟩ :: tail
      | _,_ => tail
    else tail
  | _ => []

def projectLeft (p : Priority E r) (z : Layout (E ⊕ Fin r) F₀ K r)
    (fs : List F₀) :=
  p.moves false (List.finRange r) fs (fun i => p.tag (z.basic i)) (fun t => p.tag (z.free t))

def projectRight (p : Priority E r) (z : Layout (E ⊕ Fin r) F₁ K r)
    (fs : List F₁) :=
  p.moves true fs (List.finRange r) (fun t => p.tag (z.free t)) (fun j => p.tag (z.basic j))

variable {fs₀ : List F₀} {fs₁ : List F₁}

theorem Chunk.address (ch : Chunk s x y i j a)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁) :
    (∃ u, v₀.free u = .inl a) ∧ (∃ v, v₁.free v = .inl a) := by
  constructor
  · obtain ⟨q,hq⟩ := v₀.labels.surjective (.inl a)
    cases q with
    | inr u => exact ⟨u,hq⟩
    | inl l => exact False.elim (ch.free ⟨l,by rw [←hb₀]; exact hq⟩)
  · obtain ⟨q,hq⟩ := v₁.labels.surjective (.inl a)
    cases q with
    | inr v => exact ⟨v,hq⟩
    | inl l => exact False.elim (ch.free (matched_right (i:=l) (by rw [←hb₁]; exact hq)))

variable [DecidableEq E]

theorem Chunk.heads (ch : Chunk s x y i j a)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁)
    (hc₀ : ∀ t, t ∈ fs₀) (hc₁ : ∀ t, t ∈ fs₁)
    (hu : v₀.free u = .inl a) (hv : v₁.free v = .inl a) :
    p.projectLeft v₀ fs₀ ((four s i j a vs).map (p.node s)) =
      ⟨i,u,p.t true (p.tag (s.b₀ i)) + 1⟩ :: p.projectLeft v₀ fs₀ (vs.map (p.node s)) ∧
    p.projectRight v₁ fs₁ ((four s i j a vs).map (p.node s)) =
      ⟨v,j,p.t false (p.tag (.inl a)) + 1⟩ :: p.projectRight v₁ fs₁ (vs.map (p.node s)) := by
  have l₀ := lookupSlot_hit (domain := List.finRange r) (by simp) (basic_inj p v₀) i
  have l₁ := lookupSlot_hit (domain := List.finRange r) (by simp) (basic_inj p v₁) j
  have t₀ := lookupSlot_hit hc₀ (free_inj p v₀) u
  have t₁ := lookupSlot_hit hc₁ (free_inj p v₁) v
  rw [hu] at t₀
  rw [hv] at t₁
  have hl : p.node s (false,.inl a) = .target false (p.tag (.inl a)) := by simp [node,ch.free]
  have hr : p.node s (true,.inl a) = .source true (p.tag (.inl a)) := by simp [node,ch.free]
  simp only [four,List.map_cons,basic_left,basic_right,hl,hr]
  rw [←hb₀,←hb₁]
  simp [projectLeft,projectRight,moves,l₀,l₁,t₀,t₁]

omit [DecidableEq E] in
structure Unmoved (s : c.At) (v₀ z₀ : Layout (E ⊕ Fin r) F₀ K r)
    (v₁ z₁ : Layout (E ⊕ Fin r) F₁ K r) (vs : List (V E r)) : Prop where
  atBasis : Remaining s z₀.basic z₁.basic vs
  atFree₀ : ∀ b, (false,b) ∈ vs → ∀ l, v₀.free l = b → z₀.free l = b
  atFree₁ : ∀ b, (true,b) ∈ vs → ∀ l, v₁.free l = b → z₁.free l = b

variable [DecidableEq F₀] [DecidableEq F₁]

omit [DecidableEq E] in
theorem Unmoved.advance (h : Unmoved s v₀ z₀ v₁ z₁ (four s i j a vs))
    (hn : (four s i j a vs).Nodup) (hu : v₀.free u = .inl a) (hv : v₁.free v = .inl a) :
    Unmoved s v₀ (z₀.swap i u) v₁ (z₁.swap j v) vs := by
  have hu' := h.atFree₀ _ (by simp [four]) u hu
  have hv' := h.atFree₁ _ (by simp [four]) v hv
  have rem := h.atBasis.after hn
  have hf := (List.nodup_cons.mp hn.tail).1
  have hg := (List.nodup_cons.mp hn.tail.tail).1
  constructor
  · rw [Layout.swap_basic,Layout.swap_basic,hu',hv']
    exact rem
  · intro b hb l hl
    have hne : l ≠ u := by
      rintro rfl
      rw [hu] at hl
      subst b
      exact hf (by simp [hb])
    rw [Layout.swap_free,Function.update_of_ne hne]
    exact h.atFree₀ b (by simp [four,hb]) l hl
  · intro b hb l hl
    have hne : l ≠ v := by
      rintro rfl
      rw [hv] at hl
      subst b
      exact hg (by simp [hb])
    rw [Layout.swap_free,Function.update_of_ne hne]
    exact h.atFree₁ b (by simp [four,hb]) l hl


theorem Segments.execute (p : Priority E r) (seq : Segments s x y k i vs ins outs)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁)
    (hc₀ : ∀ t, t ∈ fs₀) (hc₁ : ∀ t, t ∈ fs₁)
    (h : Unmoved s v₀ z₀ v₁ z₁ ((false,s.b₀ i)::vs)) (hn : ((false,s.b₀ i)::vs).Nodup) :
    let path := ((false,s.b₀ i)::vs).map (p.node s)
    Chain z₀.basic z₁.basic i
      (z₀.applyLeft (p.projectLeft v₀ fs₀ path)).basic
      (z₁.applyRight (p.projectRight v₁ fs₁ path)).basic ins outs := by
  induction seq generalizing z₀ z₁ with
  | @done i j a ch ht =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address hb₀ hb₁
    have hu' := h.atFree₀ _ (by simp) u hu
    have hv' := h.atFree₁ _ (by simp) v hv
    have he : z₁.basic j = .inr k := (h.atBasis.right _ (by simp [ht]) j).mpr ht
    obtain ⟨hl,hr⟩ := ch.heads (p:=p) (vs:=[]) hb₀ hb₁ hc₀ hc₁ hu hv
    unfold four at hl hr
    dsimp only
    rw [hl,hr]
    change Chain z₀.basic z₁.basic i (z₀.swap i u).basic (z₁.swap j v).basic [a] []
    rw [Layout.swap_basic,Layout.swap_basic,hu',hv']
    exact .close he
  | @more i j l a b vs ins outs ch hr hnxt tail ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ch.address hb₀ hb₁
    have hu' := h.atFree₀ _ (by simp) u hu
    have hv' := h.atFree₁ _ (by simp) v hv
    have hne : l ≠ i := by
      intro eq
      subst l
      exact (List.nodup_cons.mp hn).1 (by simp)
    have left : z₀.basic l = .inl b := (h.atBasis.left _ (by simp [hnxt]) l).mpr hnxt
    have right : z₁.basic j = .inl b := (h.atBasis.right _ (by simp [hr]) j).mpr hr
    have hf : ∀ t, z₀.basic t ≠ .inl a := by
      intro t he
      exact ch.free ⟨t,(h.atBasis.left _ (by simp) t).mp he⟩
    obtain ⟨hl,hq⟩ := ch.heads (p:=p) (vs:=(false,s.b₀ l)::vs) hb₀ hb₁ hc₀ hc₁ hu hv
    unfold four at hl hq
    dsimp only
    rw [hl,hq]
    apply Chain.more hf right left hne
    have hrem := Unmoved.advance (i:=i) (j:=j) (a:=a) (vs:=(false,s.b₀ l)::vs) h hn hu hv
    have hx := ih hrem hn.tail.tail.tail.tail
    dsimp only at hx
    rw [Layout.swap_basic,Layout.swap_basic,hu',hv'] at hx
    exact hx

theorem Segments.frozen (p : Priority E r) (seq : Segments s x y k i vs ins outs)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁)
    (hc₀ : ∀ t, t ∈ fs₀) (hc₁ : ∀ t, t ∈ fs₁) (hn : ((false,s.b₀ i)::vs).Nodup) :
    let path := ((false,s.b₀ i)::vs).map (p.node s)
    Chain s.b₀ s.b₁ i
      (v₀.applyLeft (p.projectLeft v₀ fs₀ path)).basic
      (v₁.applyRight (p.projectRight v₁ fs₁ path)).basic ins outs := by
  have h : Unmoved s v₀ v₀ v₁ v₁ ((false,s.b₀ i)::vs) :=
    ⟨⟨fun _ _ _ => by rw [hb₀], fun _ _ _ => by rw [hb₁]⟩,
      fun _ _ _ e => e, fun _ _ _ e => e⟩
  have q := seq.execute p hb₀ hb₁ hc₀ hc₁ h hn
  rw [hb₀,hb₁] at q
  exact q


variable {Δ : ℕ} {labels : List E} [DecidableEq K]
variable (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem doubling_moves {cap : ℕ} {events : List Event} (hr : 0 < r)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁)
    (hc₀ : ∀ t, t ∈ fs₀) (hc₁ : ∀ t, t ∈ fs₁)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))
    (hit : ∃ e ∈ events, cost e = .win) :
    ∃ ps, Stack.exchanges events = some ps ∧
      let path := (Stack.back ps.reverse).reverse
      ∃ (i z k : Fin r) (xs : List (V E r)) (ins outs : List E),
        s.b₀ i = .inr z ∧ ((false,s.b₀ i) :: xs).map (p.node s) = path ∧
        Segments s x y k i xs ins outs ∧
        Chain s.b₀ s.b₁ i
          (v₀.applyLeft (p.projectLeft v₀ fs₀ path)).basic
          (v₁.applyRight (p.projectRight v₁ fs₁ path)).basic ins outs ∧
        WMI.Cost.Trace.Tight c.w x y (.inr z) (.inr k) ins outs ∧
        path.length = ins.length * 4 ∧ outs.length + 1 = ins.length := by
  obtain ⟨ps,he,_,_,_,_,_,k,_,vs,walk,hm⟩ := doubling_route hp ht hl mask cut hr result hit
  obtain ⟨i,z,xs,ins,outs,_,_,hi,hrv,seq,_,tight,len₀,len₁⟩ := walk.paired hp ht
  have eq : ((false,s.b₀ i)::xs).map (p.node s) = (Stack.back ps.reverse).reverse := by
    rw [←hrv,List.map_reverse,hm]
  have nd : ((true,.inr k) :: vs).Nodup :=
    (walk.ordered hp ht).imp (fun e => by intro h; subst_vars; omega)
  have hn : ((false,s.b₀ i) :: xs).Nodup := by rw [←hrv,List.nodup_reverse]; exact nd
  have q := seq.frozen p hb₀ hb₁ hc₀ hc₁ hn
  dsimp only at q
  rw [eq] at q
  refine ⟨ps,he,i,z,k,xs,ins,outs,hi,eq,seq,q,tight,?_,len₁⟩
  simpa only [←hm,List.length_reverse,List.length_map,List.length_cons] using len₀

end WMI.GX.Net.Priority

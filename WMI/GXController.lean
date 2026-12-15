import WMI.SearchHungarian
import WMI.CostSearch

/-!
# Semantic controller and per-epoch accounting

A state packages a bounded sheet and all its matching data. The
controller dispatches the recursive search and consumes its actual
events, rather than accepting a guessed cap, path or output basis.
The position-indexed traces below are high-level semantics; this
file does not turn the controller into a flat RAM instruction list.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}

structure Stage (c : Scale D₀ D₁) (F₀ F₁ : Type) where
  p : Priority E r
  state : c.At
  x : Labels E r
  y : Labels E r
  delta : ℕ
  q : Sheet p state x y delta F₀ F₁
  bound : q.Bounded

namespace Stage
variable [DecidableEq E] [DecidableEq K] (a : Stage c F₀ F₁)

def snapshot : WMI.Cost.Trace.Snapshot c := ⟨a.state,a.x,a.y,a.delta,a.q.hp⟩

def entry : WMI.Cost.Entry := ⟨a.q.graph.dag,a.p.seeds a.state a.q.graph,[],[]⟩

def dispatch := scheduled a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut

def Win : Prop := ∃ cap es, a.dispatch = some (cap,es) ∧ ∃ e ∈ es, cost e = .win

theorem exact {cap : ℕ} {es : List Event} :
    a.dispatch = some (cap,es) ↔ a.q.phase cap es := by
  rw [dispatch,scheduled_exact]; rfl

theorem inventory :
    quantity false a.entry.tape ≤ r ∧ quantity true a.entry.tape ≤ a.q.labels.length :=
  ⟨inventory_bounds a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut false,
    inventory_bounds a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut true⟩

theorem total (hr : 0 < r) :
    ∃ cap es, a.dispatch = some (cap,es) ∧
    cap = a.entry.accepted r a.q.labels.length ∧ es = answer a.entry.tape ∧
    WMI.Cost.LastCap r a.q.labels.length (quantity false a.entry.tape)
      (quantity true a.entry.tape) cap := by
  obtain ⟨he,hc,_⟩ := a.entry.result hr a.inventory.1 a.inventory.2
  exact ⟨_,_,a.exact.mpr he,rfl,rfl,hc⟩

variable [DecidableEq F₀] [DecidableEq F₁]

/-- One successful receipt. Every mutable component and every event
is shared by the price, matching, stream and accounting conclusions.
Only the certificate's alignment permutation is not needed by the code. -/
def Commit (b : Stage c F₀ F₁) (cap : ℕ) (es : List Event) : Prop :=
  a.dispatch = some (cap,es) ∧ (∃ e ∈ es, cost e = .win) ∧
  ∃ ps, Stack.exchanges es = some ps ∧
    let ms₀ := a.q.stream₀ ps
    let ms₁ := a.q.stream₁ ps
    let z₀ := a.q.v₀.applyLeft ms₀
    let z₁ := a.q.v₁.applyRight ms₁
    let xe := a.p.editedLeft a.state es a.x
    let ye := a.p.editedRight a.state es a.y
    ∃ m, a.q.graph.Plays [] ([],[]) es (Stack.back ps.reverse) m ∧
      b.q.v₀ = z₀ ∧ b.q.v₁ = z₁ ∧
      (a.q.after₀ es).replay false ms₀ = some b.q.b₀ ∧
      (a.q.after₁ es).replay true ms₁ = some b.q.b₁ ∧
      b.q.labels = a.q.labels ∧ b.q.fs₀ = a.q.fs₀ ∧ b.q.fs₁ = a.q.fs₁ ∧ b.q.cut = a.q.cut ∧
      b.q.top = a.q.top + es.length + 1 ∧
      b.q.mask = a.p.physical z₀ z₁ a.q.fs₀ (a.q.lane₀.marks m) (a.q.lane₁.marks m) ∧
      b.x = afterLeft a.state.b₀ z₀.basic xe ∧ b.y = afterRight a.state.b₀ z₀.basic ye ∧
      b.p = a.q.updated es b.state ∧ b.delta = a.delta ∧
      b.state.deficit + 1 = a.state.deficit ∧
      ∃ (i z k : Fin r) (ins outs : List E),
        a.state.b₀ i = .inr z ∧ (∃ j, a.state.b₁ j = .inr k) ∧
        Chain a.state.b₀ a.state.b₁ i z₀.basic z₁.basic ins outs ∧
        WMI.Cost.Trace.Tight c.w xe ye (.inr z) (.inr k) ins outs ∧
        (Stack.back ps.reverse).reverse.length = ins.length * 4 ∧ outs.length + 1 = ins.length ∧
        WMI.GX.total (Sum.elim c.w (fun _ => 0)) b.state.b₀ -
          WMI.GX.total (Sum.elim c.w (fun _ => 0)) a.state.b₀ =
          (ins.map c.w).sum - (outs.map c.w).sum


omit [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] in
theorem terminal_exists {s : c.At} {x y : Labels E r} {k i : Fin r} {vs : List (V E r)}
    {ins outs : List E} (seq : Segments s x y k i vs ins outs) :
    ∃ j, s.b₁ j = .inr k := by
  induction seq with
  | done h ht => exact ⟨_,ht⟩
  | more _ _ _ _ ih => exact ih

theorem commit {cap : ℕ} {es : List Event} (hr : 0 < r)
    (exec : a.dispatch = some (cap,es)) (hit : ∃ e ∈ es, cost e = .win) :
    ∃ b : Stage c F₀ F₁, a.Commit b cap es ∧ b.state.deficit + 1 = a.state.deficit ∧
      b.delta = a.delta ∧ b.q.labels = a.q.labels := by
  have run := a.exact.mp exec
  obtain ⟨ps,parsed,u,q',m,play,hb,hz₀,hz₁,done₀,done₁,hl,hs₀,hs₁,hcut,htop,hm,
    deficit,_⟩ := a.q.advance hr run a.bound hit
  obtain ⟨ps',parsed',i,z,k,vs,ins,outs,hi,hvs,seq,chain,_,len,len'⟩ :=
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
  let b : Stage c F₀ F₁ := ⟨_,u,_,_,_,q',hb⟩
  refine ⟨b,⟨exec,hit,ps',parsed,m,play,hz₀,hz₁,done₀,done₁,hl,hs₀,hs₁,hcut,htop,hm,
    rfl,rfl,rfl,rfl,deficit,i,z,k,ins,outs,hi,terminal_exists seq,chain,tight,len,len',?_⟩,
    deficit,rfl,hl⟩
  change WMI.GX.total _ u.b₀ - _ = _
  rw [←q'.grid.left,hz₀]
  exact chain.weight hi c.w


variable [Fintype E]

def Restart (b : Stage c F₀ F₁) (cap : ℕ) (es : List Event) : Prop :=
  a.dispatch = some (cap,es) ∧ (¬∃ e ∈ es, cost e = .win) ∧
    let xe := a.p.editedLeft a.state es a.x
    let ye := a.p.editedRight a.state es a.y
    let pe := a.p.editedPriority a.q.top es
    let dist := Dist.run (edges a.state xe ye a.q.labels) (Net.initial a.state) (Fintype.card (V E r))
    ∃ D : ℕ, 0 < D ∧ D < 5*r+1 ∧
      (∃ i k, a.state.b₁ i = .inr k ∧ dist (true,.inr k) = D) ∧
      (∀ i k, a.state.b₁ i = .inr k → D ≤ dist (true,.inr k)) ∧
      b.state = a.state ∧ b.delta = a.delta + D ∧
      b.p = pe.next a.q.labels dist (a.q.top + es.length) D ∧
      b.x = lowerPrice xe (fun z => dist (false,z)) D ∧
      b.y = raisePrice ye (fun z => dist (true,z)) D ∧
      b.q.v₀ = a.q.v₀ ∧ b.q.v₁ = a.q.v₁ ∧ b.q.labels = a.q.labels ∧
      b.q.fs₀ = a.q.fs₀ ∧ b.q.fs₁ = a.q.fs₁ ∧ b.q.cut = a.q.cut ∧
      b.q.top = 2*(a.q.labels.length + r) ∧
      b.q.b₀ = b.p.resetLeft a.q.v₀ b.x ∧ b.q.b₁ = b.p.resetRight a.q.v₁ b.y ∧
      b.q.mask = b.p.freshMask a.q.labels

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem Restart.effects {a b : Stage c F₀ F₁} {cap : ℕ} {es : List Event}
    (h : a.Restart b cap es) :
    b.state = a.state ∧ a.delta < b.delta ∧ b.q.labels = a.q.labels := by
  obtain ⟨_,_,D,hD,_,_,_,hs,hd,_,_,_,_,_,hl,_⟩ := h
  exact ⟨hs,by omega,hl⟩

theorem restart {cap : ℕ} {es : List Event} (hr : 0 < r)
    (exec : a.dispatch = some (cap,es)) (miss : ¬∃ e ∈ es, cost e = .win)
    (hd : 0 < a.state.deficit) :
    ∃ b : Stage c F₀ F₁, a.Restart b cap es ∧ b.Win := by
  obtain ⟨D,hD,hmax,hfirst,hmin,q',hb,hz₀,hz₁,hl,hf₀,hf₁,hcut,htop,ht₀,ht₁,hm,
    newcap,events,hres,hit⟩ :=
    a.q.restart hr (a.exact.mp exec) a.bound miss hd
  let b : Stage c F₀ F₁ := ⟨_,a.state,_,_,_,q',hb⟩
  exact ⟨b,⟨exec,miss,D,hD,hmax,hfirst,hmin,rfl,rfl,rfl,rfl,rfl,hz₀,hz₁,hl,hf₀,hf₁,
    hcut,htop,ht₀,ht₁,hm⟩,newcap,events,b.exact.mpr hres,hit⟩

/-- A success may be immediately preceded by one exhausted search,
in which case the actual computed relabeling must be used. The list
stores every epoch, including the unsuccessful ones. -/
inductive Journey : Stage c F₀ F₁ → List (Stage c F₀ F₁ × ℕ × List Event) →
    Stage c F₀ F₁ → Prop
  | finish (a : Stage c F₀ F₁) (h : a.state.deficit = 0) : Journey a [] a
  | direct {a b out : Stage c F₀ F₁} {cap es tail}
      (step : a.Commit b cap es) (rest : Journey b tail out) :
      Journey a ((a,cap,es)::tail) out
  | adjust {a b d out : Stage c F₀ F₁} {cap es cap' es' tail}
      (miss : a.Restart b cap es) (step : b.Commit d cap' es') (rest : Journey d tail out) :
      Journey a ((a,cap,es)::(b,cap',es')::tail) out

theorem journey (hr : 0 < r) : ∃ tape out, a.Journey tape out ∧ out.state.deficit = 0 ∧
    out.q.labels = a.q.labels ∧ tape.length ≤ 2*a.state.deficit := by
  generalize hn : a.state.deficit = n
  induction n generalizing a with
  | zero => exact ⟨[],a,.finish a hn,hn,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨cap,es,hd,_⟩ := a.total hr
    by_cases hit : ∃ e ∈ es, cost e = .win
    · obtain ⟨b,hc,hb,_,hl⟩ := a.commit hr hd hit
      obtain ⟨tail,out,rest,full,labels,len⟩ := ih b (by omega)
      exact ⟨_,out,.direct hc rest,full,labels.trans hl,by simp only [List.length_cons]; omega⟩
    · obtain ⟨b,miss,c',es',res,win⟩ := a.restart hr hd hit (by omega)
      obtain ⟨d,step,hb,_,hl⟩ := b.commit hr res win
      have hx := miss.effects
      rw [hx.1] at hb
      obtain ⟨tail,out,rest,full,labels,len⟩ := ih d (by omega)
      exact ⟨_,out,.adjust miss step rest,full,(labels.trans hl).trans hx.2.2,
        by simp only [List.length_cons]; omega⟩

end Stage

section Scale

variable [DecidableEq E] [DecidableEq K] [Fintype E]
variable {labels : List E}

def boot (c : Scale D₀ D₁) (hl : ∀ e, e ∈ labels) (cut : ℕ) : Stage c E E :=
  ⟨_,_,_,_,_,firstSheet c hl cut,first_bounded c hl cut⟩

/-- Totality of one semantic GX digit: all capped searches, stack
events, price edits, guarded replays and adjustments in sequence.
This does not charge implementation of these actions in RAM. -/
theorem digit (c : Scale D₀ D₁) (hl : ∀ e, e ∈ labels) (cut : ℕ) (hr : 0 < r) :
    ∃ tape out, (boot c hl cut).Journey tape out ∧ out.q.labels = labels ∧
      tape.length ≤ 2*r ∧ ∃ full : out.state.deficit = 0,
      CommonBasis D₀ D₁ (out.q.hp.finish full).b := by
  obtain ⟨tape,out,h,full,labels',len⟩ := (boot c hl cut).journey hr
  have hz : (boot c hl cut).state.deficit = r := c.initial_deficit
  rw [hz] at len
  let a := out.q.hp.finish full
  refine ⟨tape,out,h,labels',len,full,a.left.basis,?_⟩
  have h₁ := a.right.basis
  change ((cols D₁ a.b).submatrix id a.π).det ≠ 0 at h₁
  rw [Matrix.det_permute'] at h₁
  exact right_ne_zero_of_mul h₁

end Scale

end WMI.GX.Net.Priority

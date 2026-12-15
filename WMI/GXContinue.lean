import WMI.GXController

/-!
# The monotone cursor on surviving singleton roots

A surviving singleton occupied its current slot before the last commit.
A previously failed root stays dark. The successful root itself is no
longer a singleton. These conclusions refer to the actual chronological
lane program and the concrete guarded replay.
-/
namespace WMI.GX.Augment

variable {E : Type} {r : ℕ} {L R L' R' : Slots E r} {i : Fin r} {ins outs : List E}

theorem Chain.filled (q : Chain L R i L' R' ins outs) (k : Fin r) : L' i ≠ .inr k := by
  intro h
  cases q with
  | close => simp at h
  | more _ _ _ _ tail =>
    have hx := tail.left_single h
    simp at hx

end WMI.GX.Augment

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {a b : Stage c F₀ F₁} {cap : ℕ} {es : List Event}

theorem Commit.survive (h : a.Commit b cap es) {i k : Fin r}
    (sing : b.state.b₀ i = .inr k) : a.state.b₀ i = .inr k := by
  obtain ⟨_,_,ps,_,m,_,hz₀,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,chain,_⟩ := h
  rw [←b.q.grid.left,hz₀] at sing
  exact chain.left_single sing

theorem Commit.dark (h : a.Commit b cap es) (hr : 0 < r) {i k : Fin r}
    (sing : b.state.b₀ i = .inr k)
    (hd : a.q.b₀.Dark i ∨ Event.ret (.source false (a.p.tag (.inr k))) ∈ es) :
    b.q.b₀.Dark i := by
  have hs := h.survive sing
  obtain ⟨exec,_,ps,_,m,play,_,_,done₀,_⟩ := h
  have ready := a.q.admissible₀ hr (a.exact.mp exec)
  have solo : a.q.lane₀.solo i = true := by
    change (a.q.v₀.basic i).isRight = true
    rw [a.q.grid.left,hs]; rfl
  have hdark := a.q.begin₀.dark play ready solo (by
    change a.q.b₀.Dark i ∨ Event.ret (.source false (a.p.tag (a.q.v₀.basic i))) ∈ es
    rwa [a.q.grid.left,hs])
  have hf : (a.q.after₀ es).Front (a.q.stream₀ ps) (a.q.lane₀.marks m) :=
    (a.q.begin₀.run play ready).epoch.1
  obtain ⟨d,he,_,kept,_⟩ := hf.complete false
  rw [done₀] at he
  obtain rfl := Option.some.inj he
  exact kept _ hdark

theorem Commit.seed (h : a.Commit b cap es) (hr : 0 < r) :
    ∃ (ps : List Stack.Exchange) (i z : Fin r), Stack.exchanges es = some ps ∧
      a.state.b₀ i = .inr z ∧
      (Stack.back ps.reverse).reverse.head? = some (.source false (a.p.tag (.inr z))) ∧
      ∀ k, b.state.b₀ i ≠ .inr k := by
  obtain ⟨exec,hit,ps,parsed,_,_,hz₀,_⟩ := h
  obtain ⟨ps',parsed',i,z,_,vs,_,_,hi,hvs,_,chain,_⟩ :=
    doubling_moves a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut hr a.q.grid.left
      a.q.grid.right a.q.hc₀ a.q.hc₁ (a.exact.mp exec) hit
  obtain rfl := Option.some.inj (parsed'.symm.trans parsed)
  refine ⟨ps',i,z,parsed,hi,?_,?_⟩
  · rw [←hvs,List.map_cons,basic_left,hi]; rfl
  · rw [←b.q.grid.left,hz₀]
    exact chain.filled

end WMI.GX.Net.Priority.Stage

import WMI.SearchRestart
import WMI.GXNext

/-!
# Restarting the actual sheet after an unsuccessful capped search

The live edits certify exhaustion. Finite-distance relaxation gives
the clipped adjustment and a new tight path; that path survives the
shadow mask of the reset sheet. Capped doubling therefore succeeds
without hypothesizing a second successful transcript.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ : ℕ}
variable [DecidableEq E]

theorem first_bounded (c : Scale D₀ D₁) {labels : List E} (hl : ∀ e, e ∈ labels) (cut : ℕ) :
    (firstSheet c hl cut).Bounded := by
  intro i z
  change (first r hl).t i _ ≤ 1
  cases i <;> simp [first]

namespace Sheet
variable [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E]

theorem restart (q : Sheet p s x y Δ F₀ F₁) {cap : ℕ} {es : List Event}
    (hr : 0 < r) (run : q.phase cap es) (bound : q.Bounded)
    (miss : ¬∃ e ∈ es, cost e = .win) (hd : 0 < s.deficit) :
    let xe := p.editedLeft s es x
    let ye := p.editedRight s es y
    let pe := p.editedPriority q.top es
    let dist := Dist.run (edges s xe ye q.labels) (initial s) (Fintype.card (V E r))
    ∃ D : ℕ, 0 < D ∧ D < 5*r+1 ∧
      (∃ i k, s.b₁ i = .inr k ∧ dist (true,.inr k) = D) ∧
      (∀ i k, s.b₁ i = .inr k → D ≤ dist (true,.inr k)) ∧
      let pn := pe.next q.labels dist (q.top + es.length) D
      let xn := lowerPrice xe (fun z => dist (false,z)) D
      let yn := raisePrice ye (fun z => dist (true,z)) D
      ∃ q' : Sheet pn s xn yn (Δ+D) F₀ F₁, q'.Bounded ∧
        q'.v₀ = q.v₀ ∧ q'.v₁ = q.v₁ ∧ q'.labels = q.labels ∧
        q'.fs₀ = q.fs₀ ∧ q'.fs₁ = q.fs₁ ∧ q'.cut = q.cut ∧
        q'.top = 2*(q.labels.length+r) ∧ q'.b₀ = pn.resetLeft q.v₀ xn ∧
        q'.b₁ = pn.resetRight q.v₁ yn ∧ q'.mask = pn.freshMask q.labels ∧
        ∃ cap' es', q'.phase cap' es' ∧ ∃ e ∈ es', cost e = .win := by
  intro xe ye pe dist
  obtain ⟨hp,hex⟩ := q.exhaustion hr run miss
  obtain ⟨D,hD,hmax,⟨i,k,hi,hk,_,path⟩,hmin,hp'⟩ := Net.search hp q.hl hd hex
  have hb : ∀ i z, pe.t i (pe.tag z) ≤ q.top + es.length :=
    fun i z => edit_bound p q.top es i (p.tag z) (bound i z)
  have ht' := next_valid hp (q.edited_valid hr run) q.hl hb (Dist.enough _ _ _ le_rfl) D
  refine ⟨D,hD,hmax,⟨i,k,hi,hk⟩,hmin,?_⟩
  intro pn xn yn
  have hb' : ∀ i z, pn.t i (pn.tag z) ≤ 2*(q.labels.length+r) :=
    fun i z => (pe.compressed_top q.hl dist (q.top + es.length) D i z).le
  let q' := freshSheet hp' ht' q.hl q.hc₀ q.hc₁ hb'
    q.grid.left q.grid.right q.grid.mat₀ q.grid.mat₁ q.cut
  refine ⟨q',hb',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact visible_success hp' ht' q.hl (pn.freshMask q.labels) q.cut hr
    (pn.fresh_visible q.hl path)

end Sheet
end WMI.GX.Net.Priority


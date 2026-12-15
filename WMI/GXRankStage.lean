import WMI.GXRankResult

/-!
# The next Stage's exact physical endpoint tape

The only runtime preparation required by this theorem is the old
post-edit endpoint data, the geometry, and the static comparison
deck/index. Distances and priorities are computed, not supplied.
The proof covers the entire endpoint set, including the frozen
placeholders whose distance fields can contain arbitrary old words.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.RAM WMI.GX.Bits WMI.GX.Dist WMI.Search Physical
open Physical.Book Physical.Book.Link

variable {E K : Type} [Field K] {r b cap a p M : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u z : Stage c E E} {es : List Event} [DecidableEq E] [DecidableEq K] [Fintype E]

def adjustedCost (b : ℕ) (entry : Receipt c E E) :=
  let n := entry.1.q.labels.length
  Link.overhead n r b (2*(n+r)) + 40*bankCost b entry + 484*(2*(n+r)+1)

theorem Restart.adjusted (miss : u.Restart z cap es) (hr : 0 < r)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) (s : State b)
    (edits : V E r → Bool) (clock : u.ClockEnvelope u.q.labels.length)
    (small : u.Small M) (fit : 2*(M+1+5*r) < 2^b) :
    let g := book u nd space
    let X := u.p.editedLeft u.state es u.x
    let Y := u.p.editedRight u.state es u.y
    let P := u.p.editedPriority u.q.top es
    let d := Link.distances g u.state X Y
    let n := 2*(u.q.labels.length+r)
    (∀ e m, 5*r+1+(Mate.distance c X Y e m).toNat < 2^b) →
    Current g u.state P X Y edits s p a (u.q.top+es.length) →
    ∃ k t, Exec adjustRank s k t ∧ k ≤ adjustedCost b (u,cap,es) ∧
      WMI.PivotCache.Bank.Controls s t ∧ NormalFrame g s t a n ∧
      t.reg 230 = word b a ∧ t.reg 231 = word b n ∧ t.reg 242 = word b g.limit ∧
      Output z.p z.q.labels z.x z.y d t a ∧ Mate.Image g.directory t d ∧
      Sorted z.p z.q.labels z.x z.y d t g.limit := by
  intro g X Y P d n room input
  have net : Desc.Network g u.state X Y u.delta :=
    ⟨u.q.priced hr (u.exact.mp miss.1),u.q.grid.left,u.q.grid.right,u.q.grid.mat₀,
      u.q.grid.mat₁,room⟩
  have no : es.any (fun e => cost e == .win) = false := by simpa using miss.2.1
  have eq : bankCost b (u,cap,es) = Dispatch.reservation g u.state X Y := by
    simp only [bankCost,frontCost,maskedOne,no,Bool.false_eq_true,ite_false]
    rfl
  have cost_eq : adjustedCost b (u,cap,es) = normalCost g u.state X Y n := by
    simp only [adjustedCost,eq]
    rfl
  have ht (i : Bool) (l : E ⊕ Fin r) : P.t i (P.tag l) ≤ u.q.top+es.length :=
    u.p.edit_bound _ _ _ _ (u.bound i l)
  obtain ⟨hx,hy⟩ := miss.clipped small fit
  obtain ⟨run,_,D,_,limit,terminal,minimal,_,_,hp,hx',hy',_,_,hl,_⟩ := miss
  have cut : Emit.Cut u.state d D := ⟨limit.le,terminal,minimal⟩
  rw [hx'] at hx
  rw [hy'] at hy
  rw [cost_eq,hl,hp,hx',hy']
  exact repriced net input cut ht (adjusted_range hr run (by omega) clock) hx hy

end WMI.GX.Net.Priority.Stage

import WMI.GXBuffers
import WMI.CostReceipts

/-!
# Joining search, pivot and endpoint accounting on one actual digit

The price snapshots, live capped searches, pivot streams and final
matching come from a single journey. The only counting input to
`invoice` is the local live source potential, independent of the journey.
No claim is made here about machine instruction counts.
-/

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Cost.Trace
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r n : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [Fintype E]
variable [DecidableEq F₀] [DecidableEq F₁]
variable {a out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {k : ℕ}

theorem Blocks.all_slots (D : Debit c F₀ F₁) (u : Blocks a tape out k)
    (hr : 0 < r) (hn : r ≤ n) (hlen : a.q.labels.length ≤ n) (hinit : a.state.deficit = r) :
    (u.steps D hr hn hlen hinit).perfect = out.q.hp.finish u.finish := by
  unfold Steps.perfect Blocks.steps
  simp only [u.end_eq,Stage.snapshot]

structure Statement (c : Scale D₀ D₁) (n : ℕ) where
  steps : Steps c n
  paths : Successes c
  aligned : paths.last = steps.perfect.b
  buffers : WMI.Cost.Buffers steps.scale paths.paths

def Paid (a : Stage c F₀ F₁) (tape : List (Receipt c F₀ F₁)) (out : Stage c F₀ F₁)
    (full : out.state.deficit = 0) (s : Statement c n) : Prop :=
  a.Journey tape out ∧ s.steps.perfect = out.q.hp.finish full ∧
  (List.ofFn fun i => (s.paths.enter i).length) = pivotCounts tape ∧
  ∃ (D : Debit c F₀ F₁) (k : ℕ) (u : Blocks a tape out k)
      (hlen : a.q.labels.length = n) (hinit : a.state.deficit = r),
    s.steps = u.steps D s.steps.rankPos s.steps.width hlen.le hinit ∧
    s.buffers.left = u.flushLeft ∧ s.buffers.right = u.flushRight

section
variable {labels : List E} {cut : ℕ} {endAt : Stage c E E}
variable {events : List (Receipt c E E)} {hl : ∀ z, z ∈ labels}

theorem Journey.invoice (j : (boot c hl cut).Journey events endAt)
    (hr : 0 < r) (hn : r ≤ n) (hlen : labels.length = n)
    (full : endAt.state.deficit = 0) (D : Debit c E E) :
    ∃ s : Statement c n, Paid (boot c hl cut) events endAt full s := by
  obtain ⟨k,⟨u⟩⟩ := j.split
  obtain ⟨paths,final,link⟩ := j.successes hr full
  have len : (boot c hl cut).q.labels.length = n := hlen
  have init : (boot c hl cut).state.deficit = r := c.initial_deficit
  let steps := u.steps D hr hn len.le init
  have hp : steps.perfect = endAt.q.hp.finish full := u.all_slots D hr hn len.le init
  have hal : paths.last = steps.perfect.b := by rw [hp,final]
  let s : Statement c n := ⟨steps,paths,hal,j.buffers u steps rfl paths link⟩
  exact ⟨s,j,hp,link,D,k,u,len,init,rfl,rfl,rfl⟩
end

theorem Paid.effective {full : out.state.deficit = 0} {s : Statement c n}
    (receipt : a.Paid tape out full s) :
    ∃ (k : ℕ) (u : Blocks a tape out k),
      s.steps.size = u.size ∧ s.buffers.left = u.flushLeft ∧ s.buffers.right = u.flushRight ∧
      ∀ i < u.size, (s.steps.tries i).count = (u.epochs i).length ∧
        ∀ j, ∀ hj : j < (u.epochs i).length,
          let z := (u.epochs i)[j]
          let e := (s.steps.tries i).entry j
          ∃ lo, z.1.q.Cursor lo ∧ z.1.liveEntry lo = e ∧
            z.1.liveDispatch lo = some (e.accepted r n,answer e.tape) ∧
            z.2.2 = (z.1.q.past lo).flatMap Frozen.darkTriple ++ answer e.tape := by
  obtain ⟨_,_,_,D,k,u,hlen,hinit,heq,hl,hr⟩ := receipt
  refine ⟨k,u,by rw [heq];rfl,hl,hr,?_⟩
  intro i hi
  have hp := s.steps.rankPos
  rw [heq]
  exact ⟨u.replay_length D hlen.le hi,fun j hj => u.replay_run D hp hlen hi hj⟩

end
end WMI.GX.Net.Priority.Stage

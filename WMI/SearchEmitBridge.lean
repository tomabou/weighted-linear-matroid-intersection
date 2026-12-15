import WMI.SearchEmitFeed

/-!
# From frozen basis and online support probes through the pivot queue

One fixed compiled command, including halt, computes the active
seeds, their clock correction, the event transcript, the first
physical pivot and the new cursor. At exhaustion the command clears
the cursor instead. The theorem is parametric in the support engine;
it neither assumes an incoming event tape nor proves the desired
fast rate for an arbitrary instance of that engine.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Emit WMI.RAM

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A A' : Stage c F₀ F₁} {lo b k base keys p n cap l h : ℕ} {s : State b}
variable {eg : Engine b A.q.graph} {σ₀ : F₀ ≃ Fin n} {σ₁ : F₁ ≃ Fin n} {es : List Event}

def probeCost (A : Stage c F₀ F₁) (lo k : ℕ) (F : Fees) :=
  let ts := (A.liveEntry lo).tape
  22*(r-lo)+51+k+(74+F.unit)*(answer ts).length+
    F.left * quantity false ts + F.right * quantity true ts

theorem Feed.cut (h : Feed A lo eg s base keys p k) :
    eg.first ≤ Emit.queue p r A.q.labels.length ∧ eg.first < 2^b := by
  have a := h.arena
  have b := eg.split
  have c := h.high
  unfold Emit.queue Emit.tape Emit.scratch at *
  omega

variable [DecidableEq F₀] [DecidableEq F₁]

theorem Commit.drive (hc : A.Commit A' cap es) (hr : 0 < r) (cur : A.q.Cursor lo)
    (g : Feed A lo eg s base keys p k)
    (left : s.reg 178 = word b l) (right : s.reg 179 = word b h)
    (L : Parser.Bank s l eg.first (A.p.tag ∘ A.q.v₀.basic) (A.p.tag ∘ A.q.v₀.free) σ₀)
    (R : Parser.Bank s h eg.first (A.p.tag ∘ A.q.v₁.basic) (A.p.tag ∘ A.q.v₁.free) σ₁) :
    let e := A.liveEntry lo
    let out := answer e.tape
    let u := Emit.queue p r A.q.labels.length
    A.liveDispatch lo = some (e.accepted r A.q.labels.length,out) ∧
    ∃ t clocks ps m ms, Stack.exchanges out = some ps ∧ A.q.stream₀ ps = m::ms ∧
      Exec (driver eg.code) s clocks t ∧ clocks+1 ≤ probeCost A lo k eg.fees ∧
      (∀ i : Word b, i.val < eg.first → t.mem i = s.mem i) ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) out ∧
      t.reg 170 = word b 0 ∧ (t.reg 165).val = 4*(A.q.stream₀ ps).length ∧
      Parser.Queue t σ₀ σ₁ u (A.q.stream₀ ps) (A.q.stream₁ ps) ∧
      PivotCache.Labels.Args t base l m.g (σ₀ m.h) ∧
      (t.reg 141).val = A.q.nextCursor lo out ∧
      lo < (t.reg 141).val ∧ (t.reg 141).val ≤ r ∧ A'.q.Cursor (t.reg 141).val ∧
      (∀ side, quantity side e.tape + A'.potential (t.reg 141).val side ≤ A.potential lo side) ∧
      A'.q.v₀ = A.q.v₀.applyLeft (A.q.stream₀ ps) ∧
      A'.q.v₁ = A.q.v₁.applyRight (A.q.stream₁ ps) := by
  intro e out u
  obtain ⟨v,cpu,run,hk,inp,labels,rows,pl,pr,_,mem⟩ := g.events
  obtain ⟨live,t,n',ps,m,ms,parsed,head,he,hc',frame,good⟩ :=
    hc.machine hr cur inp (L.shift g.cut.2 mem g.cut.1) (R.shift g.cut.2 mem g.cut.1)
      labels rows (pl.trans left) (pr.trans right)
  refine ⟨live,t,_,ps,m,ms,parsed,head,.seq run he,?_,?_,?_,good⟩
  · rw [Fees.answer] at hk
    unfold probeCost;dsimp only
    simp only [Nat.add_mul] at hk ⊢
    omega
  · intro i hi
    rw [frame i (Or.inl (hi.trans_le g.cut.1)),mem i hi]
  · exact inp.tape.frame (fun i hi => frame i (Or.inl hi)) inp.low
      ((Nat.le_add_right _ _).trans_lt inp.high)

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem Restart.drive [Fintype E] (hc : A.Restart A' cap es) (hr : 0 < r) (cur : A.q.Cursor lo)
    (g : Feed A lo eg s base keys p k) :
    let e := A.liveEntry lo
    let out := answer e.tape
    A.liveDispatch lo = some (e.accepted r A.q.labels.length,out) ∧
    ∃ t clocks, Exec (driver eg.code) s clocks t ∧ clocks+1 ≤ probeCost A lo k eg.fees ∧
      (∀ i : Word b, i.val < eg.first → t.mem i = s.mem i) ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) out ∧
      t.reg 170 = word b 1 ∧ t.reg 141 = word b 0 ∧ A'.q.Cursor (t.reg 141).val := by
  intro e out
  obtain ⟨v,cpu,run,hk,inp,_,_,_,_,_,mem⟩ := g.events
  obtain ⟨live,t,n',he,hc',frame,good⟩ := hc.machine hr cur inp
  refine ⟨live,t,_,.seq run he,?_,?_,?_,good⟩
  · rw [Fees.answer] at hk
    unfold probeCost;dsimp only
    simp only [Nat.add_mul] at hk ⊢
    omega
  · intro i hi
    rw [frame i (Or.inl (hi.trans_le g.cut.1)),mem i hi]
  · exact inp.tape.frame (fun i hi => frame i (Or.inl hi)) inp.low
      ((Nat.le_add_right _ _).trans_lt inp.high)


theorem probe_program [Fintype E] (choice : A.Commit A' cap es ∨ A.Restart A' cap es)
    (hr : 0 < r) (cur : A.q.Cursor lo)
    (g : Feed A lo eg s base keys p k) (text : (driver eg.code).span < 2^b)
    (left : s.reg 178 = word b l) (right : s.reg 179 = word b h)
    (L : Parser.Bank s l eg.first (A.p.tag ∘ A.q.v₀.basic) (A.p.tag ∘ A.q.v₀.free) σ₀)
    (R : Parser.Bank s h eg.first (A.p.tag ∘ A.q.v₁.basic) (A.p.tag ∘ A.q.v₁.free) σ₁) :
    let e := A.liveEntry lo
    let out := answer e.tape
    A.liveDispatch lo = some (e.accepted r A.q.labels.length,out) ∧
    ∃ t clocks, run (compile (driver eg.code)) clocks (word b 0) s = some t ∧
      clocks ≤ probeCost A lo k eg.fees ∧
      (∀ i : Word b, i.val < eg.first → t.mem i = s.mem i) ∧
      Parser.Tape t (Emit.tape p r A.q.labels.length) out ∧ A'.q.Cursor (t.reg 141).val ∧
      ((A.Restart A' cap es ∧ t.reg 170 = word b 1 ∧ t.reg 141 = word b 0) ∨
       (A.Commit A' cap es ∧ t.reg 170 = word b 0 ∧
         ∃ ps m ms, Stack.exchanges out = some ps ∧ A.q.stream₀ ps = m::ms ∧
           Parser.Queue t σ₀ σ₁ (Emit.queue p r A.q.labels.length) (A.q.stream₀ ps) (A.q.stream₁ ps) ∧
           PivotCache.Labels.Args t base l m.g (σ₀ m.h) ∧ (t.reg 141).val = A.q.nextCursor lo out ∧
           A'.q.v₀ = A.q.v₀.applyLeft (A.q.stream₀ ps) ∧
           A'.q.v₁ = A.q.v₁.applyRight (A.q.stream₁ ps))) := by
  rcases choice with hit | miss
  · obtain ⟨live,t,cpu,ps,m,ms,parse,head,he,hk,keep,tape,flag,_,queue,ready,next,_,_,cursor,_,rest⟩ :=
      hit.drive hr cur g left right L R
    exact ⟨live,t,cpu+1,he.run_compile text,hk,keep,tape,cursor,
      .inr ⟨hit,flag,ps,m,ms,parse,head,queue,ready,next,rest⟩⟩
  · obtain ⟨live,t,cpu,he,hk,keep,tape,flag,zero,cursor⟩ := miss.drive hr cur g
    exact ⟨live,t,cpu+1,he.run_compile text,hk,keep,tape,cursor,.inl ⟨miss,flag,zero⟩⟩

end WMI.GX.Net.Priority.Stage


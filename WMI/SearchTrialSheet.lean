import WMI.SearchTrialArchive

/-!
# Actual live-sheet producer: active roots, leases, retries and parser input

All trials, including the rejected ones, are charged. A single
five-word header persists across retries; it contains no information
from the returned script.
-/
namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Trials WMI.RAM

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : Stage c F₀ F₁} {lo b k base keys p : ℕ} {s : State b} {J : Trials.Job}
variable {setup left right : Cmd}

def probe (setup left right : Cmd) :=
  Cmd.seq SeedRAM.code (.seq (block Trials.stamp) (Trials.code (machine setup left right)))

structure Launch (A : Stage c F₀ F₁) (lo : ℕ) (s : State b) (base keys p : ℕ)
    (J : Trials.Job) (setup left right : Cmd) : Prop where
  fit : SeedRAM.Fit b (A.seedJob base keys p lo)
  tags : A.NormalTags
  clock : 2*A.q.top+1 < 2^b
  args : SeedRAM.Args s (A.seedJob base keys p lo)
  resident : Resident s A base keys lo
  rank : J.r=r
  size : J.n=A.q.labels.length
  timestamp : J.top=A.q.liveTop lo
  bound : J.n*J.r+2*J.r < 2^b
  width : 30 < 2^b
  registered : s.reg 165=word b J.header
  queue : s.reg 163=word b J.queue
  room : p+3*r ≤ J.header
  low : J.header+5 ≤ J.base
  head : J.base ≤ J.beginAt 1
  order : Monotone J.beginAt
  space : ∀ h, 0 < h → h ≤ J.r →
    J.beginAt h ≤ J.output h ∧
      J.output h + 2*(answer (A.liveEntry lo).tape).length ≤ J.queue
  high : J.queue+(answer (A.liveEntry lo).tape).length < 2^b
  stage : ∀ v : State b, Archive J v p (A.q.active lo) →
    (∀ z : Word b, z.val<p ∨ J.base ≤ z.val → v.mem z=s.mem z) →
    (∀ j : Reg, 92 ≤ j.val → (j.val<150 ∨ 161<j.val) → v.reg j=s.reg j) →
    Setup setup left right J v A.q.graph (A.q.active lo)

theorem Launch.produce (g : Launch A lo s base keys p J setup left right)
    (hr : 0 < r) (cur : A.q.Cursor lo) :
    let e := A.liveEntry lo
    let n := A.q.labels.length
    let out := J.output (e.accepted r n)
    ∃ t cpu i, Exec (probe setup left right) s cpu t ∧
      cpu ≤ 22*(r-lo)+29+Trials.spent J (i+1) ∧ i ≤ r.log2+1 ∧
      e.accepted r n=capAt r i ∧ (∀ j < i, 2^j < r) ∧
      Parser.Input t out J.queue (answer e.tape) ∧
      p ≤ out ∧ (t.reg 160).val = A.q.liveTop lo ∧ ∀ z : Word b, z.val<p → t.mem z=s.mem z := by
  intro e n out
  have rank := g.rank
  have size := g.size
  have room := g.room
  have low := g.low
  have count := A.q.active_bound lo
  have q := g.high
  have pos : 0 < J.r := rank.symm ▸ hr
  have width : J.base < 2^b := by
    have u := g.head
    obtain ⟨l,h⟩ := g.space 1 (by decide) pos
    omega
  obtain ⟨v,k,go,le,res,clock⟩ := seed_execution g.fit g.tags g.clock g.args g.resident
  have keep (j : Reg) (hj : j.val<150 ∨ 161<j.val) : v.reg j=s.reg j := res.preserved _ hj
  have row : v.reg 102=word b J.r :=
    (keep _ (by decide)).trans (g.args.rows.trans (congrArg (word b) rank.symm))
  have col : v.reg 140=word b J.n :=
    (keep _ (by decide)).trans (g.args.limit.trans (congrArg (word b) size.symm))
  obtain ⟨data,fr,pins⟩ := stamped (J:=J) (p:=p) (ss:=A.q.active lo) row col
    (clock.trans g.timestamp.symm) ((keep _ (by decide)).trans g.args.dest) res.count
    ((keep _ (by decide)).trans g.registered) res.records (by omega) low width
  let w := execute Trials.stamp v
  have pre (z : Word b) (hz : z.val<p ∨ J.base ≤ z.val) : w.mem z=s.mem z := by
    refine (fr _ (by omega)).trans (res.frame _ ?_)
    change z.val<p ∨ p+3*(A.q.active lo).length ≤ z.val
    omega
  have regs (i : Reg) (hi : 92 ≤ i.val) (key : i.val<150 ∨ 161 < i.val) :
      w.reg i=s.reg i := (pins _ hi).trans (keep _ key)
  have ordered : Nested.Ordered A.q.graph := A.p.columns_by_rank A.state A.q.labels
  have seeds : Nested.Correct A.q.graph (A.q.active lo) := by
    intro x hx
    rw [A.q.active_live] at hx
    obtain ⟨_,_,_,_,rfl⟩ := A.q.live_iff.mp hx
    rw [forgot]
  have safe : Safe J b (reference A.q.graph.dag (A.q.active lo) [] []) := by
    have ht := (v.reg 160).isLt
    rw [clock,←g.timestamp] at ht
    have h₀ := A.inventory.1
    have h₁ := A.inventory.2
    rw [A.live_quantity cur] at h₀ h₁
    refine ⟨pos,g.bound,g.width,ht,by omega,g.head,g.order,g.space,g.high,?_,?_⟩
    · rw [rank];exact (Nat.le_add_left _ _).trans h₀
    · rw [size];exact (Nat.le_add_left _ _).trans h₁
  obtain ⟨t,cpu,i,run,fee,idx,done,prev,inp,top,mem⟩ :=
    launch safe data.header ((regs _ (by decide) (by decide)).trans g.queue)
      (trial ordered seeds (g.stage w data pre regs))
  rw [rank,size] at done
  have acc : e.accepted r n=capAt r i := by
    change (doubling r A.q.labels.length A.q.graph.dag (A.q.active lo) [] [] |>.getD (0,[])).1=_
    rw [done];rfl
  have height : 0 < capAt r i := lt_min (Nat.pow_pos (by decide)) hr
  unfold out
  rw [acc]
  rw [rank] at inp
  refine ⟨t,_,i,.seq go (.seq (block_exec _ _) run),?_,by rwa [rank] at idx,rfl,?_,inp,?_,
    top.trans g.timestamp,?_⟩
  · change k+(12+cpu) ≤ _
    omega
  · rwa [rank] at prev
  · have lo := g.head.trans (g.order height)
    have hi := (g.space _ height ((min_le_right _ _).trans rank.ge)).1
    omega
  · exact fun z hz => (mem _ (by omega)).trans (pre _ (.inl hz))

end WMI.GX.Net.Priority.Stage

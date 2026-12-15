import WMI.PivotMarkReset

/-!
# Live-launch ABI on arbitrary epochs

The actual signed price/priority tape and actual basis labels imply
the root reader's data precondition. In particular the root positions
need not be materialized by a separate scan, even after a suffix hit.
The trial producer's geometry and numerical setup remain separate.
-/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q : ℕ} {s t v : State b}
  {A : Problem F r n} {m : Match A d (i+1)} {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool}

theorem reader (ha : A.admissible d) (O : Official B u) (U : Stamp u)
    (image : PivotCache.Labels.Image s (SlotsInit.index false r n)
      (SlotsInit.inv false r n) (B.layout false).labels)
    (I : Edit.Initial u s (keybase r n) f) (lo : ℕ) :
    Stage.Resident s u (SlotsInit.index false r n) (keybase r n) lo := by
  constructor
  · intro j _
    rw [←u.q.grid.left,O.tags,←O.left.basic]
    exact image.fwd (.inl j)
  · intro _ k _ _
    have E := official ha O U
    let z : V (Solver.Ground n r) r := (false,.inr k)
    have hx := (I _ (Edit.old u f z) (by rw [List.getElem?_map,E.exists_at u.q.hl z];rfl)).2.1
    change (s.mem (word b (keybase r n+4*(2*u.p.tag (.inr k)+0)+1))).val=u.p.t false (u.p.tag (.inr k)) at hx
    rw [show 4*(2*u.p.tag (.inr k)+0)=8*u.p.tag (.inr k) by omega] at hx
    exact (word_round _).symm.trans (congrArg (word b) hx)

structure Source (P : Engines e η g h) (u : Solver.Phase m) (s : State b)
      (lo p Q : ℕ) : Prop where
  cursor : u.q.Cursor lo
  image : Mark.Image s (P.cell n+5) u
  pins : StateOut s r n u.state.deficit lo u.q.top (P.cell n) p Q
  cut : u.q.cut=0
  fit : SeedRAM.Fit b (u.seedJob (SlotsInit.index false r n) (keybase r n) p lo)
  tags : u.NormalTags
  clock : 2*u.q.top+1 < 2^b
  args : SeedRAM.Args s (u.seedJob (SlotsInit.index false r n) (keybase r n) p lo)
  resident : Stage.Resident s u (SlotsInit.index false r n) (keybase r n) lo
  bound : u.q.labels.length*r+2*r < 2^b
  width : 30 < 2^b
  count : (s.reg 143).val=u.state.deficit
  gap : P.cell n+5+(n+r+r) ≤ p

theorem geometry (P : Engines e η g h) (ha : A.admissible d) {y : ℕ} (wide : 3≤y) :
    P.cell n+5+(n+r+r)+3*r+5 ≤ ptr (P.tier y) n := by
  have hr := ha.1
  have hn := ha.2.1
  have gap := (P.region y (P.space hr hn)).2
  have room : (n+2)^3≤(n+2)^y := Nat.pow_le_pow_right (by omega) wide
  have h₀ : 9+6*n ≤ (n+2)^3 := by nlinarith [Nat.zero_le (n^3)]
  omega

theorem prepared (ha : A.admissible d) (O : Official B u) (U : Stamp u)
    (image : PivotCache.Labels.Image s (SlotsInit.index false r n)
      (SlotsInit.inv false r n) (B.layout false).labels)
    (I : Edit.Initial u s (keybase r n) f)
    (cover : Mark.Image s (P.cell n+5) u)
    (pins : StateOut s r n u.state.deficit lo u.q.top (P.cell n) p Q)
    (cut : u.q.cut=0) (cur : u.q.Cursor lo) (cap : lo≤r)
    (gap : P.cell n+5+(n+r+r) ≤ p) (fit : p+3*r<2^b) :
    Source P u s lo p Q := by
  have hr := ha.1
  have hn := ha.2.1
  have sp := P.space hr hn
  have stop := (P.arrays sp).trans (P.region 0 sp).1
  have exp : 6≤P.reserve := by have := sp.right;unfold Engines.reserve Bank.next;omega
  have lim := (Nat.pow_le_pow_right (by omega : 0<n+2) exp).trans_lt (show (n+2)^P.reserve < 2^b by
    change P.cell n < 2^b;omega)
  have clk := U.clock.bound
  have capClock := Stage.natural_bound hr hn (show n+r≤n+r from le_rfl)
  have len : u.q.labels.length=n+r := by rw [U.labels,Solver.length]
  have defic := U.clock.2.1
  have quad : (n+r)*r+2*r≤(n+2)^6 := by
    have hsq : (n+2)^3 ≤ (n+2)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (show (n+r)*r+2*r≤(n+2)^3 by nlinarith [Nat.zero_le (n^3)]).trans hsq
  have width : 30<2^b :=
    lt_trans (show 30<3^6 by decide) ((Nat.pow_le_pow_left (by omega : 3≤n+2) _).trans_lt lim)
  have card := U.clock.2.1
  unfold Stage.eventMax at capClock
  refine ⟨cur,cover,pins,cut,?_,(official ha O U).normal,by omega,?_,reader ha O U image I lo,
    by rw [len];exact quad.trans_lt lim,width,?_,gap⟩
  · rw [Stage.seedJob,len,cut]
    have arr := (SlotsInit.bounds false r n).2.trans stop
    have low : keybase r n+8*(n+r+r) ≤ SlotsInit.stop r n := by
      unfold keybase First.layout SlotsInit.stop Seed.limit Seed.second Seed.first Slots.base
      dsimp;omega
    unfold Seed.cols at arr
    constructor <;> try dsimp
    all_goals omega
  · rw [Stage.seedJob,len,cut];exact pins.args
  · rw [pins.args.deficit]
    exact word_exact (show u.state.deficit<2^b by omega)

variable [DecidableEq F] {J : Trials.Job} {setup left right : Cmd}

theorem Source.launch (H : Source P u s lo p Q) (rank : J.r=r) (size : J.n=u.q.labels.length)
    (timestamp : J.top=u.q.liveTop lo) (hdr : J.header=p+3*r) (queue : J.queue=Q)
    (low : J.header+5 ≤ J.base) (head : J.base ≤ J.beginAt 1) (order : Monotone J.beginAt)
    (space : ∀ h, 0 < h → h ≤ J.r →
      J.beginAt h ≤ J.output h ∧ J.output h+2*(answer (u.liveEntry lo).tape).length ≤ J.queue)
    (high : J.queue+(answer (u.liveEntry lo).tape).length < 2^b)
    (stage : ∀ v : State b, Trials.Archive J v p (u.q.active lo) →
      (∀ x : Word b, x.val<p ∨ J.base ≤ x.val → v.mem x=s.mem x) →
      (∀ j : Reg, 92 ≤ j.val → (j.val<150 ∨ 161<j.val) → v.reg j=s.reg j) →
      Trials.Setup setup left right J v u.q.graph (u.q.active lo)) :
    Stage.Launch u lo s (SlotsInit.index false r n) (keybase r n) p J setup left right := by
  exact ⟨H.fit,H.tags,H.clock,H.args,H.resident,rank,size,timestamp,by rw [rank,size];exact H.bound,
    H.width,by rw [hdr];exact H.pins.head,by rw [queue];exact H.pins.queue,
    hdr.ge,low,head,order,space,high,stage⟩

end WMI.PivotCache.Rebase.Register

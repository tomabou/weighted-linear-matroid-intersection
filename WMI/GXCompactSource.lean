import WMI.GXCompactHigh

/-! # Derive the compact launch predicates from the live phase and the journal adapter -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.Search.Cut
variable {ℓ N : ℕ} {reorder : Cmd} {Γ K A : ℝ} {hb₀ : 2^0≤b}
set_option maxHeartbeats 2600000




/-- Every input needed by the generic cap launcher, at the state
*after* the journal pointer is raised. The queue value is independent
of the compact problem size. -/
structure Source (u : Stage c E E) (t : State b) (n lo p : ℕ) : Prop where
  head : t.reg 165=word b (p+3*r)
  dest : t.reg 163=word b (highQueue b)
  cur : u.q.Cursor lo
  bound : u.q.labels.length*r+2*r<2^b
  room : highQueue b+Stage.eventMax r u.q.labels.length<2^b
  bits : 1<b
  hr : 0<r
  width : 30<2^b
  seed : SeedRAM.Fit b (u.seedJob (SlotsInit.index false r n) (keybase r n) p lo)
  tags : u.NormalTags
  clock : 2*u.q.top+1<2^b
  args : SeedRAM.Args t (u.seedJob (SlotsInit.index false r n) (keybase r n) p lo)
  resident : Stage.Resident t u (SlotsInit.index false r n) (keybase r n) lo

theorem Page.reader (U : Page P H hb π σ perm ℓ y j f u B s)
    (ar : QueueStart P (VBank.Z P r n H perm) s t) (lo : ℕ) :
    Stage.Resident t u (SlotsInit.index false r n) (keybase r n) lo := by
  have mem : t.mem=s.mem := ar.aligned.mem
  constructor
  · intro i _
    rw [mem,←u.q.grid.left,U.aligned.tags,←U.aligned.left.basic]
    exact (U.live.axes.one false).labels.fwd (.inl i)
  · intro _ k _ _
    rw [mem]
    let z : V E r := (false,.inr k)
    have hx := (U.keys _ (Edit.old u f z)
      (by rw [List.getElem?_map,U.stamp.aligned.exists_at u.q.hl z];rfl)).2.1
    change (s.mem (word b (keybase r n+4*(2*u.p.tag (.inr k)+0)+1))).val=u.p.t false (u.p.tag (.inr k)) at hx
    rw [show 4*(2*u.p.tag (.inr k)+0)=8*u.p.tag (.inr k) by omega] at hx
    exact (word_round _).symm.trans (congrArg (word b) hx)

theorem Page.source (U : Page P H hb π σ perm ℓ y j f u B s)
    (ar : QueueStart P (VBank.Z P r n H perm) s t) (cut : u.q.cut=0)
    (gap : P.cell n+5+(n+r+r)≤ptr y n) (fit : ptr y n+3*r<2^b) :
    Source u t n (s.reg 141).val (ptr y n) := by
  have sp := U.live.axes.room.old
  have hr := sp.pos
  have hn := sp.rank
  have stop := (P.arrays sp).trans (P.region 0 sp).1
  have exp : 6≤P.reserve := by have := sp.right;unfold Engines.reserve Bank.next;omega
  have lim := (Nat.pow_le_pow_right (by omega : 0<n+2) exp).trans_lt (show (n+2)^P.reserve < 2^b by
    change P.cell n < 2^b;omega)
  have clk := U.stamp.clock.bound
  have capClock := Stage.natural_bound hr hn (show n+r≤n+r from le_rfl)
  have len := U.stamp.length
  have quad : (n+r)*r+2*r≤(n+2)^6 := by
    have hsq : (n+2)^3 ≤ (n+2)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (show (n+r)*r+2*r≤(n+2)^3 by nlinarith [Nat.zero_le (n^3)]).trans hsq
  have width : 30<2^b :=
    lt_trans (show 30<3^6 by decide) ((Nat.pow_le_pow_left (by omega : 3≤n+2) _).trans_lt lim)
  have wide : 1<b := by
    by_contra! le
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) le)) (by omega : 2^1<2^b)
  have preserved (i : Reg) (hi : 92 ≤ i.val) (a : i≠179) (b : i≠185) (c : i≠203) (d : i≠163) :
      t.reg i=s.reg i := (ar.aligned.reg i hi a b c).trans (lift_saved _ i hi d)
  have cap := U.within
  refine ⟨(preserved _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans U.output.head,
    ar.queue wide,U.cursor,by rw [len];exact quad.trans_lt lim,?_,wide,hr,width,?_,
    U.stamp.aligned.normal,by omega,?_,U.reader ar _⟩
  · rw [len,highQueue]
    have h : 2^b=2^(b-1)*2 := by rw [←Nat.pow_succ,show (b-1).succ=b by omega]
    omega
  · rw [Stage.seedJob,len,cut]
    have arr := (SlotsInit.bounds false r n).2.trans stop
    have low : keybase r n+8*(n+r+r) ≤ SlotsInit.stop r n := by
      unfold keybase First.layout SlotsInit.stop Seed.limit Seed.second Seed.first Slots.base
      dsimp;omega
    unfold Seed.cols at arr
    unfold Stage.eventMax at capClock
    constructor <;> try dsimp
    all_goals omega
  · rw [Stage.seedJob,len,cut]
    constructor
    all_goals rw [preserved _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    all_goals first | exact U.output.args.labels | exact U.output.args.rows | exact U.output.args.limit |
      exact U.output.args.low | exact U.output.args.dest | exact U.output.args.deficit |
      exact U.output.args.top | exact U.output.args.keys | exact U.output.args.cut

end WMI.PivotCache.Rebase.Register.Generic

import WMI.CostReducedClosedScalar
import WMI.CostReducedMirrorArmed
import WMI.GXCompactBudget

/-! Compact full-scale assembly around the exact signed-GX inner code.
The only separate implementation obligation is the stated inner Stage
service; cold/warm initialization and terminal export are actual commands. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F] {q b r n d g h cut cw cv i P : ℕ} {a : Problem F r n}
variable {s t : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)}
local instance decEqComposer : DecidableEq F := Classical.decEq F

structure RoomOf (B : Twin.Engines e η g h) (a : Problem F r n) (b cw cv : ℕ)
    (keep : Finset (Fin n)) (P : ℕ) : Prop where
  rank : 0<r
  enough : r≤keep.card
  small : keep.card≤r^2
  smaller : keep.card<n
  cw : wordBits cw keep.card≤b
  cv : wordBits cv keep.card≤b
  dual : Room B (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) 0 b
  slots : SlotsInit.stop r keep.card<2^b
  cell : B.cell keep.card<2^b
  layout : Slots.base r keep.card+10*r≤P
  pinned : stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0≤P
  input : scratch r keep.card+keep.card+r≤scratch r n
  output : lowProfile r+1+keep.card≤P
  count : keep.card+2<2^b
  text : (Cold.Enter.code B).span<2^b

theorem RoomOf.compact (R : RoomOf B a b cw cv keep P) :
    Slots.base r keep.card+10*r<2^b := by
  have h := R.slots
  unfold SlotsInit.stop Seed.limit Seed.second Seed.first at h
  omega

theorem RoomOf.mirror (R : RoomOf B a b cw cv keep P) :
    RoomOf B a b cw cv keep (ProfileMirror.addr B keep.card) := by
  have V := PlaceFixed.slab_entry B R.dual.old
  have one : 2^0≤keep.card+2 := by norm_num
  have pin : stop (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) q 0≤
      ProfileMirror.addr B keep.card :=
    (VBank.axes_top R.dual one).trans V.2.1
  have lo := R.dual.slots_low.trans pin
  have H : lowProfile r+1+keep.card≤Slots.base r keep.card+10*r := by
    unfold lowProfile Slots.base scratch Cold.right Cold.left
    omega
  have hi : Slots.base r keep.card+10*r≤ProfileMirror.addr B keep.card := by
    unfold SlotsInit.stop Seed.limit Seed.second Seed.first at lo
    omega
  exact ⟨R.rank,R.enough,R.small,R.smaller,R.cw,R.cv,R.dual,R.slots,R.cell,hi,pin,R.input,H.trans hi,R.count,R.text⟩

structure CycleEnd (B : Twin.Engines e η g h) (m : Current a keep d (i+1))
    (out : WMI.Cost.Wide.Semantic.Phase m) (full : out.state.deficit=0)
    (lab : Fin keep.card ≃ Kept keep) (P : ℕ) (s t : State b) (hb : 1<b) where
  book : Twin.Book F r keep.card
  perm : Bool→Fin (Seed.cols r keep.card) ≃ Fin (Seed.cols r keep.card)
  banks : Present B (Cold.Enter.layout B r keep.card 0 perm) book t 0 (by omega)
  aligned : Twin.Aligned (seedEquiv lab) (columnEquiv lab) (columnEquiv lab) book out
  empty : book.Empty
  profile : Profile t P lab
  input : Prepared t e a d lab
  scalar : Scalar t (close m out full) lab
  digit : t.reg 190=s.reg 190

structure Inner (B : Twin.Engines e η g h) (a : Problem F r n) (d b cut : ℕ)
    (code : Cmd) (hb : 1<b) (η rate : ℝ) : Prop where
  run : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
    {i} {m : Current a keep d (i+1)} {s : State b},
    keep.card≤r^2 → Budget m →
    Armed (a:=a) (d:=d) B s (by omega) (Wide.next m) (ProfileMirror.addr B keep.card) lab cut →
    (s.reg 190).val=i →
    ∃ (t : State b) (j : ℕ) (R : Wide.Round m) (out : WMI.Cost.Wide.Semantic.Phase m)
      (full : out.state.deficit=0) (tape : List (Stage.Receipt (Wide.next m) (Kept keep ⊕ Fin r) (Kept keep ⊕ Fin r))),
      Exec code s j t ∧ ((j:ℕ):ℝ)≤rate*WMI.Cost.ledger R.buffers ((r:ℝ)^η) ∧
      (compactBoot (Wide.next m) lab cut).Paid tape out full (WMI.Cost.Wide.Semantic.charges R) ∧
      Nonempty (CycleEnd B m out full lab (ProfileMirror.addr B keep.card) s t hb)

structure Warm (B : Twin.Engines e η g h) (m : Current a keep d (i+1))
    (lab : Fin keep.card ≃ Kept keep) (P : ℕ) (s : State b) (hb : 1<b) where
  book : Twin.Book F r keep.card
  perm : Bool→Fin (Seed.cols r keep.card) ≃ Fin (Seed.cols r keep.card)
  banks : Present B (Cold.Enter.layout B r keep.card 0 perm) book s 0 (by omega)
  seeded : ∀ x, Rebase.Seeded (book.cache x) (compactDictionary (Wide.next m) lab x)
  profile : Profile s P lab
  resident : Resident (execute Counter.tick s) e lab m
  budget : Budget m

inductive Ready (B : Twin.Engines e η g h) (ha : a.admissible d) (cw cv : ℕ) (hb : 1<b)
    (keep : Finset (Fin n)) (lab : Fin keep.card ≃ Kept keep) :
    {i : ℕ} → Current a keep d i → State b → Prop where
  | cold {s : State b} {P G : ℕ} :
      RoomOf B a b cw cv keep P → B.cell keep.card≤P → Located.Image s e a d P G lab →
      Ready B ha cw cv hb keep lab (seed keep ha) s
  | warm {i : ℕ} {m : Current a keep d (i+1)} {s : State b} :
      RoomOf B a b cw cv keep (ProfileMirror.addr B keep.card) →
      Nonempty (Warm B m lab (ProfileMirror.addr B keep.card) s hb) →
      Ready B ha cw cv hb keep lab m s
  | done {m : Current a keep d 0} {s : State b} :
      LiftOutput.Input s (lowProfile r) (lowBasis r keep.card) (WideImage.label lab) (WideImage.basis lab m.b) →
      LiftOutput.Room b r keep.card (lowProfile r) (lowBasis r keep.card) → Ready B ha cw cv hb keep lab m s

def startCode (B : Twin.Engines e η g h) := Cmd.seq (startup B) (ProfileMirror.ensure B.reserve)

def scaleCode (B : Twin.Engines e η g h) (code : Cmd) :=
  Cmd.seq (startCode B) (.seq code finishScale)

theorem close_is_round {out : WMI.Cost.Wide.Semantic.Phase m} {tape}
    {full : out.state.deficit=0} (R : Wide.Round m)
    (h : (compactBoot (Wide.next m) lab cut).Paid tape out full (WMI.Cost.Wide.Semantic.charges R)) :
    R.finish=close m out full := by
  have eq : R.steps.perfect=out.q.hp.finish full := h.2.1
  unfold Wide.Round.finish close
  rw [←eq]
  congr

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

import WMI.GXCompactPlate
import WMI.GXCompactClock
import WMI.GXCompactMargin
import WMI.CostReducedResumeGeneric

/-! # A miss on the live compact tape, through edit and repricing -/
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
set_option maxHeartbeats 1800000

/-- In particular, all n+1 cells of the input profile just below the
outer spills survive the failed period, typed edit and cold restart. -/
def Remains (P : Engines e η g h) (n r : ℕ) (s w : State b) :=
  ∀ x : Word b, x.val < keybase r n ∨
    (keybase r n+8*(n+r+r)≤x.val ∧ x.val<Seed.limit r n) ∨
    (VBank.top P n≤x.val ∧ x.val≤P.cell n) ∨
    x.val=P.cell n+4 → w.mem x=s.mem x

variable [DecidableEq E] [DecidableEq F] [Fintype E]

theorem repair_after_miss (I : Present P (PlaceFixed.layout P r n H perm) B t H hb)
    (empty : B.Empty) (before : Twin.Aligned π σ σ B u) (after : Twin.Aligned π σ σ B z)
    (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n H perm) H)
    (K : Ticket D t) (flag : t.reg 170=word b 1)
    (ret : VBank.Generic.RetainedAbove D t)
    (labels : u.q.labels = List.ofFn σ.symm) (A : Edit.Aligned u.p u.q.labels)
    (init : Edit.Initial u s (keybase r n) f)
    (wages : ∀ j, s.mem (word b ((First.layout r n).wt+u.p.tag (.inl j)))=Signed.enc b (c.w j))
    (clean : ∀ side l, Clean b r (Plate.costAt u es side l))
    (step : u.Restart z cap es) (clock : u.ClockEnvelope u.q.labels.length)
    (small : u.Small M) (fit : 2*(M+1+5*r) < 2^b)
    (safe : 2*(u.q.top+es.length+1)+1<2^b)
    (room : ∀ v m, 5*r+1+(Mate.distance c (Plate.costAt u es false)
      (Plate.costAt u es true) v m).toNat < 2^b)
    (width : ptr (P.tier (q+25)) n < 2^b) (lanes : 2^H≤n+2) :
    ∃ k w, Exec (.seq (Resume.code P.reserve) (resume P)) t k w ∧
      k ≤ P.reserve+49+28*(answer (u.liveEntry D.lo).tape).length +
        (P.reserve+50+fee q (e 0).val b H n u cap es) ∧
      Repriced P (PlaceFixed.layout P r n H perm) H hb π σ z B w ∧
      VBank.Live P B w H hb perm ∧ Remains P n r s w := by
  have len : u.q.labels.length=n+r := by rw [labels,List.length_ofFn]
  have sp := I.room.old
  obtain ⟨k,v,ex,bound,time,_,still,frame,edits,_,_,_,_,key⟩ :=
    Resume.Generic.raw sp A len small (by omega) safe I.rows I.cols step.1 D K ret.1 init
  have tape := tape_low r n
  have addr : 1 < keybase r n := by
    have := sp.pos
    unfold keybase First.layout;dsimp;omega
  have T := keep_price (t:=v) I (fun _ _ _ => frame _ (by omega))
  have hD := D.bounds
  have high : space P r n < 2^b := S.marks.trans_lt (hD.1.trans_lt ((Nat.le_add_right _ _).trans_lt hD.2))
  have slots : SlotsInit.stop r n ≤ VBank.top P n :=
    I.room.slots_low.trans (VBank.axes_top (perm:=perm) I.room lanes)
  have top := VBank.top_cell P sp
  have low : SlotsInit.stop r n≤space P r n := by unfold space;omega
  have L := plate T before labels A edits clean low high
  have seed : Seed.limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have wages' : ∀ j, v.mem (word b ((First.layout r n).wt+u.p.tag (.inl j)))=Signed.enc b (c.w j) := by
    intro j
    have idx := A.normal.1 j
    have lh : (First.layout r n).wt+u.p.tag (.inl j) < keybase r n := by
      unfold keybase First.layout;dsimp;omega
    have hw := word_exact (b:=b) (lh.trans (by omega))
    rw [frame _ (.inl (by rw [hw];exact lh)),ret.1 _ (by rw [hw];omega)]
    exact wages j
  obtain ⟨l,w,go,bill,prices,packed,fr⟩ :=
    resume_exec T labels empty before after time key (still.trans flag) L wages' step
      clock small fit room width lanes
  refine ⟨_,w,.seq ex go,Nat.add_le_add bound bill,prices,packed,?_⟩
  intro x hx
  have below : space P r n ≤ D.first := S.marks
  unfold space at below
  have h₁ : x.val<space P r n := by unfold space;omega
  have h₂ : x.val < keybase r n ∨ keybase r n+8*(n+r+r)≤x.val := by omega
  rw [fr x (.inl h₁) h₂,frame x (by omega)]
  rcases hx with l|l|l
  · exact ret.1 x (by omega)
  · exact ret.1 x l.2
  · exact ret.2 x (by omega) (by omega) (by omega) (by unfold maskStart;omega)


theorem miss (I : VBank.Live P B s H hb perm) (fits : P.Fits n b) (sl : B.slack)
    (C : Twin.Aligned π σ σ B u) (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n H perm) H)
    (old : WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) s (maskStart P n) u)
    (labels : u.q.labels = List.ofFn σ.symm) (A : Edit.Aligned u.p u.q.labels)
    (init : Edit.Initial u s (keybase r n) f)
    (wages : ∀ j, s.mem (word b ((First.layout r n).wt+u.p.tag (.inl j)))=Signed.enc b (c.w j))
    (clean : ∀ side l, Clean b r (Plate.costAt u es side l))
    (step : u.Restart z cap es) (clock : u.ClockEnvelope u.q.labels.length)
    (small : u.Small M) (fit : 2*(M+1+5*r) < 2^b)
    (safe : 2*(u.q.top+es.length+1)+1<2^b)
    (room : ∀ v m, 5*r+1+(Mate.distance c (Plate.costAt u es false)
      (Plate.costAt u es true) v m).toNat < 2^b)
    (width : ptr (P.tier (q+25)) n < 2^b) (lanes : 2^H≤n+2)
    (text : (VBank.period P probe).span<2^b) :
    ∃ v cpu k w, Exec (VBank.period P probe) s cpu v ∧ v.reg 170=word b 1 ∧
      Exec (.seq (Resume.code P.reserve) (resume P)) v k w ∧
      ((cpu+1:ℕ):ℝ)≤TwinDual.Generic.parserFee D+boundaryFee P r n H 8+2 ∧
      k ≤ P.reserve+49+28*(answer (u.liveEntry D.lo).tape).length +
        (P.reserve+50+fee q (e 0).val b H n u cap es) ∧
      Repriced P (PlaceFixed.layout P r n H perm) H hb π σ z B.clear w ∧
      VBank.Live P B.clear w H hb perm ∧ Remains P n r s w := by
  obtain ⟨v,cpu,run,_,bound,T,empty,post,K,flag,_,_,ret⟩ :=
    VBank.Generic.period_miss I fits sl C D S old step lanes text
  obtain ⟨k,w,edit,bill,R,V,frame⟩ :=
    repair_after_miss T.axes empty C.clear post D S K flag ret labels A init wages clean
      step clock small fit safe room width lanes
  exact ⟨v,cpu,k,w,run,flag,edit,bound,bill,R,V,frame⟩

end WMI.PivotCache.Rebase.Register.Generic

import WMI.PivotAxisLift
import WMI.PivotAxisBoot
import WMI.PivotResidentPause

/-! # The failed epoch, with both mirror refresh costs -/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

open WMI.GX.Net.Physical.Book.Link.Build
theorem pause (ha : A.admissible d) (width : Range r n d b) (active : Active m)
    (I : ReverseMirror.Place.Live P B s H hb perm θ) (hL : 2^H≤n+2)
    (W : Ready P (VBank.Z P r n H perm) H hb y j u B s) (data : Values m s) (fits : P.Fits n b)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D (VBank.Z P r n H perm) H) (step : u.Restart z cap es)
    (text : (ReverseMirror.Place.period P probe).span<2^b) :
    ∃ t v a k, Exec (ReverseMirror.Place.period P probe) s a t ∧ t.reg 170≠word b 0 ∧
      Exec (Resume.code P.reserve) t k v ∧
      ((a+k+1:ℕ):ℝ) ≤ missFee D H 8 + ReverseMirror.Place.bootFee P r n H ∧ Paused P (VBank.Z P r n H perm) H hb u z es B.clear v ∧
      (∀ x : Word b, x.val<keybase r n ∨ (keybase r n+8*(n+r+r)≤x.val ∧ x.val<Seed.limit r n) ∨
        (ReverseMirror.Place.top P n≤x.val ∧ x.val≤P.cell n) →
        v.mem x=s.mem x) := by
  have port := W.live
  obtain ⟨f,keys⟩ := W.initial
  have aligned := official ha W.aligned W.phase
  obtain ⟨t,a,run,_,bound,T,empty,O,K,flag,cursor,_,fr⟩ :=
    ReverseMirror.Place.period_miss I fits W.slack W.aligned D S port.image step hL
      (by have := W.position.array;have := W.position.fit;omega) text
  have top := ReverseMirror.Place.top_cell P I.primal.axes.room.old
  have T := T.primal.axes
  obtain ⟨k,v,edit,fee,time,low,status,save,tape,_,_,_,labels,prices⟩ :=
    Resume.raw ha width active aligned W.phase T.rows T.cols step.1 D K fr.1 keys
  have h₀ := W.position.array
  have h₁ := W.position.fit
  have h₂ := S.below
  have h₃ : P.cell n+5+(n+r+r)≤D.first := S.marks
  have h₄ := T.room.slots_low
  have end₁ : stop (VBank.Z P r n H perm) q H ≤ ReverseMirror.Place.top P n :=
    (ReverseMirror.Place.reverse_before T.room hL).trans (by unfold ReverseMirror.Place.start ReverseMirror.Place.top PlaceFixed.slabBase;omega)
  have h₅ : Seed.limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have lim := tape_low r n
  have len : u.q.labels.length=n+r := by rw [W.phase.labels,Solver.length]
  have beg : 1<keybase r n := by have := ha.1;unfold keybase First.layout;dsimp;omega
  have J := keep_price (t:=v) T (fun x h _ => save _ (by omega))
  have kept (x : Word b)
      (hx : x.val<keybase r n ∨ (keybase r n+8*(n+r+r)≤x.val ∧ x.val<Seed.limit r n) ∨
        (ReverseMirror.Place.top P n≤x.val ∧ x.val≤P.cell n) ) :
      v.mem x=s.mem x := by
    apply (save _ (by omega)).trans
    rcases hx with h|h|h
    · exact fr.1 x (by omega)
    · exact fr.1 x h.2
    · exact fr.2 x h.1 (by omega) (.inl h.2) (.inl (by unfold maskStart;omega))
  have data' := data_keep (t:=v) data (W.position.low T) (fun x h => kept x (.inl h))
  have oldCount : v.mem (word b (P.cell n+4))=word b u.state.deficit := by
    have hw := word_exact (b:=b) (show P.cell n+4<2^b by omega)
    rw [save _ (.inr (by omega)),
        fr.2 _ (by omega) (by omega) (.inr hw.ge) (.inl (by unfold maskStart;omega))]
    exact port.pins.image
  have oldDigit : Twin.Spill.Parked v P.reserve n (word b i) := by
    have hw := word_exact (b:=b) (show P.cell n<2^b by omega)
    change v.mem (word b (P.cell n))=_
    rw [save _ (.inr (by omega)),
      fr.2 _ (by omega) (by omega) (.inl hw.le) (.inl (by unfold maskStart;omega))]
    exact W.digit
  have R := base (p:=space P r n) width active W.phase J W.aligned.clear aligned tape
    (by unfold space;omega) (by unfold space;omega)
  refine ⟨t,v,a,k,run,?_,edit,?_,⟨J,empty,W.aligned.clear,O,⟨_,R⟩,data',oldDigit,oldCount,
    time,labels,prices,low.trans cursor,status.trans flag⟩,kept⟩
  · rw [flag]
    exact wNonzero (by omega) (by decide)
  · have toll := Nat.cast_le (α:=ℝ) |>.mpr fee
    unfold missFee
    push_cast at toll bound ⊢
    linarith only [toll,bound]

noncomputable def fixedFee (P : Engines e η g h) (r n H y j : ℕ) (R : ℝ) :=
  boundaryFee P r n H 8 + R + ReverseMirror.Place.bootFee P r n H +
    ((P.reserve+50+4+activateFee P r n H y j .miss:ℕ):ℝ)

def paired (C : Calls) (P : Engines e η g h) : Calls := { C with repair := .seq C.repair (arm P) }
abbrev pass (C : Calls) (P : Engines e η g h) (y j : ℕ) :=
  Cmd.seq (ReverseMirror.Place.period P (query C))
    (.branch 170 ((paired C P).failure P.reserve y j) (winning P.reserve y j))
abbrev program (C : Calls) (P : Engines e η g h) (y j : ℕ) :=
  ScaleLoop.program (pass C P y j) (TwinDual.boundary P 8)

structure Clients (G : Directory P m b H) (C : Calls) (hb : 2^H≤b)
    (y j : ℕ) (K R : ℝ) : Prop where
  input : A.admissible d
  phase : Active m
  bounds : Range r n d b
  width : P.Fits n b
  spatial : Cap P r n H b y
  text : (program C P y j).span<2^b
  nonneg : 0≤K
  reload : 0≤R
  untouched : visible G
  bootText : (ReverseMirror.Place.boot P).span<2^b
  job : ∀ {orig perm u B s}, Live G orig (VBank.Z P r n H perm) hb y j u B s →
    Aligned P u B s hb perm → 0<u.state.deficit →
    Lifted (Z:=VBank.Z P r n H perm) P u s C y K
  sort : ∀ {perm} {u z : Solver.Phase m} {cap es B orig s}, u.Restart z cap es → Stamp u →
    Jumped P (VBank.Z P r n H perm) H hb u z es B s → G.ok (VBank.Z P r n H perm) u s.mem → Image orig s (P.cell n) →
    ∃ T perm t k, Exec C.repair s k t ∧ (k:ℝ)≤R ∧ Primed G orig hb z T perm t ∧
      t.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧
      ∀ x : Word b, x.val<keybase r n → t.mem x=s.mem x


theorem Clients.text₀ (D : Clients G C hb y j K R) :
    (ReverseMirror.Place.period P (query C)).span<2^b := by
  have tx := D.text
  simp only [program,ScaleLoop.program,pass,Cmd.span] at tx
  omega

theorem Clients.depleted (D : Clients G C hb y j K R)
    (L : Live G orig (VBank.Z P r n H perm) hb y j u B s) (I : Aligned P u B s hb perm)
    (step : u.Restart z cap es) (pos : 0<u.state.deficit) :
    ∃ T perm v k,
      Exec (pass C P y j) s k v ∧
      ((k+2:ℕ):ℝ) ≤ weight P y j K u (s.reg 141).val + fixedFee P r n H y j R ∧
      T.Empty ∧ Aligned P z T v hb perm ∧ Live G orig (PlaceFixed.layout P r n H perm) hb y j z T v ∧
      ∀ x : Word b, x.val<keybase r n → v.mem x=s.mem x := by
  have hi := L.ready.position.fit
  have bound := L.ready.position.array
  obtain ⟨packet,span,cursor,_,price⟩ := lifted_offer L.ready L.keys (D.job L I pos) step.1
  obtain ⟨θ,mir,_⟩ := I.body
  obtain ⟨t,w,a,k,run,failed,edit,tax,post,kept⟩ :=
    pause D.input D.bounds D.phase mir D.spatial.lanes L.ready L.data D.width packet span step D.text₀
  obtain ⟨v,rack,mem,tagged⟩ := post.jump
  have gap := ReverseMirror.Place.top_cell P mir.primal.axes.room.old
  have unchanged (x : Word b) (l : ReverseMirror.Place.top P n≤x.val) (h : x.val≤P.cell n) : v.mem x=s.mem x :=
    (congrFun mem x).trans (kept x (.inr (.inr ⟨l,h⟩)))
  have org := L.pins.move (v:=v) (fun x l w => unchanged x (by omega) w) (by omega)
  have dir := D.untouched (after:=v.mem) L.directory (fun x l w => unchanged x l (by omega))
  obtain ⟨T,perm,o,k₁,fix,fee,S,old,raw⟩ := D.sort step L.ready.phase tagged dir org
  have digit : orig.reg 190=word b i := L.pins.1.symm.trans L.ready.digit
  obtain ⟨u',k₂,act,paid,ready,wit,low⟩ :=
    again D.input D.spatial D.untouched D.bootText S digit L.ready.phase L.ready.live.cut step (old.trans tagged.old) j
  let count := a+(1+(k+(P.reserve+50+((k₁+k₂))))+1)
  have ex : Exec (pass C P y j) s count u' := by
    cases act with
    | seq cold put =>
      unfold count
      rw [← Nat.add_assoc k₁]
      exact .seq run (.yes failed (.seq edit (.seq rack (.seq (.seq fix cold) put))))
  refine ⟨T,perm,u',count,ex,?_,S.base.empty,wit,ready,?_⟩
  · have total := tax.trans (add_le_add_left price _)
    have charge := Nat.cast_le (α:=ℝ) |>.mpr paid
    change (↑(k₂+1) : ℝ)≤↑(activateFee P r n H y j .miss) at charge
    unfold count weight fixedFee
    push_cast at total charge ⊢
    linarith only [total,charge,fee]
  · intro x hx
    have key := tape_low r n
    have bot : Seed.limit r n≤SlotsInit.stop r n := Nat.le_add_right _ _
    exact (low x (by omega)).trans ((raw x hx).trans
      ((congrFun mem x).trans (kept x (.inl hx))))

end Axis
end WMI.PivotCache.Rebase.Register

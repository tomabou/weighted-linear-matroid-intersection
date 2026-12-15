import WMI.PivotRegisterBase
import WMI.PivotRegisterFresh

/-!
# Exhaustion hands an edited dual view to the restart computation

Both numerical views are committed before the restart. The two live
price tracks, the runtime-built directories, and the unchanged digit
and deficit all refer to the very same machine state. The two clocks
below exclude only the subsequent repricing, activation and reset.
-/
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

open WMI.GX.Net.Physical.Book.Link.Build WMI.Search.Cut

def space (P : Engines e η g h) (r n : ℕ) := P.cell n+5+(n+r+r)

structure Paused (P : Engines e η g h) (Z : TwinDual.Layout r n) (H : ℕ) (hb : 2^H≤b)
    (u z : Solver.Phase m) (es : List Event) (B : Twin.Book F r n) (s : State b) : Prop where
  packed : Present P Z B s H hb
  empty : B.Empty
  before : Official B u
  after : Official B z
  base : ∃ f, Plate.Base u s (keybase r n) (space P r n) es f (Atlas.sources r n)
  data : Values m s
  digit : Twin.Spill.Parked s P.reserve n (word b i)
  old : s.mem (word b (P.cell n+4))=word b u.state.deficit
  top : s.reg 226=word b (u.q.top+es.length)
  labels : s.reg 140=word b (n+r)
  prices : s.reg 230=word b (keybase r n)
  cleared : s.reg 141=word b 0
  flag : s.reg 170=word b 1

theorem Paused.weights (U : Paused P Z H hb u z es B s) (l : Solver.Ground n r) :
    s.mem (word b ((First.layout r n).wt+u.p.tag (.inl l)))=Signed.enc b ((round m).w l) :=
  wages U.before U.data l

variable [DecidableEq F]

def exhaustion (P : Engines e η g h) (kd : ℕ) (probe : Cmd) :=
  Cmd.seq (period P kd probe) (Resume.code P.reserve)

noncomputable def missFee (D : Delivery (n:=n) P probe s u) (H kd : ℕ) : ℝ :=
  parserFee D+boundaryFee P r n H kd+2+
    ((P.reserve+49+28*(answer (u.liveEntry D.lo).tape).length : ℕ) : ℝ)

theorem pause (ha : A.admissible d) (width : Range r n d b) (active : Active m)
    (W : Ready P Z H hb y j u B s) (data : Values m s) (fits : P.Fits n b)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H) (step : u.Restart z cap es)
    (addr : Z.keys=Bank.ptr kd n) (text : (period P kd probe).span<2^b) :
    ∃ t v a k, Exec (period P kd probe) s a t ∧ t.reg 170≠word b 0 ∧
      Exec (Resume.code P.reserve) t k v ∧
      ((a+k+1:ℕ):ℝ) ≤ missFee D H kd ∧ Paused P Z H hb u z es B.clear v ∧
      (∀ x : Word b, x.val<keybase r n ∨ (keybase r n+8*(n+r+r)≤x.val ∧ x.val<Seed.limit r n) ∨
        (stop Z q H≤x.val ∧ x.val≤P.cell n) →
        v.mem x=s.mem x) := by
  have port := W.live
  obtain ⟨f,keys⟩ := W.initial
  have aligned := official ha W.aligned W.phase
  obtain ⟨t,a,run,_,bound,T,empty,O,K,flag,cursor,_,fr⟩ :=
    period_miss W.packed fits W.slack W.aligned D S port.image step addr text
  obtain ⟨k,v,edit,fee,time,low,status,save,tape,_,_,_,labels,prices⟩ :=
    Resume.raw ha width active aligned W.phase T.rows T.cols step.1 D K fr.1 keys
  have h₀ := W.position.array
  have h₁ := W.position.fit
  have h₂ := S.below
  have h₃ : P.cell n+5+(n+r+r)≤D.first := S.marks
  have h₄ := T.room.slots_low
  have h₅ : Seed.limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have lim := tape_low r n
  have len : u.q.labels.length=n+r := by rw [W.phase.labels,Solver.length]
  have beg : 1<keybase r n := by have := ha.1;unfold keybase First.layout;dsimp;omega
  have J := keep_price (t:=v) T (fun x h _ => save _ (by omega))
  have kept (x : Word b)
      (hx : x.val<keybase r n ∨ (keybase r n+8*(n+r+r)≤x.val ∧ x.val<Seed.limit r n) ∨
        (stop Z q H≤x.val ∧ x.val≤P.cell n) ) :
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

end WMI.PivotCache.Rebase.Register

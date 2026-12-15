import WMI.PivotAxisCanon

/-! # Installing the compact bank descriptors for the identity permutation -/
namespace WMI.PivotCache.Rebase.Register.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n g h d i k y H Q : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d i}


open WMI.PivotCache.TwinDual (bankTop bankEnd)
set_option maxHeartbeats 1000000


open WMI.PivotCache.TwinDual
open WMI.PivotCache.Twin.OuterPins

def config (P : Engines e η g h) (Q : ℕ) :=
  Cmd.seq (tables 8 true)
    (.seq (Height.code Q) (.seq (Cold.Meta.code q g h (PlaceFixed.edge P)) (Height.code Q)))

def configFee (P : Engines e η g h) (r n Q : ℕ) :=
  2*(8+52+6*cols r n)+2*Height.clocks Q n+Cold.Meta.ticks g h (PlaceFixed.edge P)

theorem init (U : Base P B s hb) (clean : B.Empty)
    (ph : H=depth r n Q) (pow : r^(3*(Q+4))<2^b)
    (hL : 2^H≤n+2) (hb' : 1<b)
    (fit : P.cell n<2^b) (text : (Cold.Meta.code q g h (PlaceFixed.edge P)).span<2^b) :
    ∃ t k, Exec (config P Q) s k t ∧ k≤configFee P r n Q ∧
      Cold.Primal P (coords P r n H) B t H hb ∧
      t.reg 246=word b H ∧ t.reg 247=word b (2^H) ∧
      ∀ a : Word b, a.val<SlotsInit.stop r n ∨ P.cell n-2≤a.val → t.mem a=s.mem a := by
  let M := U.addr
  let Z := coords P r n H
  have lim : stop Z q H+4≤P.cell n := PlaceFixed.stops_before_spill P M.old hL (ident r n)
  have high : TwinDual.start g h n false≤stop Z q H :=
    (M.prior false).trans ((M.scanOrder false).trans (M.revStop false))
  have L (x : Bool) : SlotsInit.stop r n≤here 8 r n true x := M.mapLow x
  have U' (x : Bool) : here 8 r n true x+cols r n≤TwinDual.start g h n false := M.mapHi x
  have f : 1<here 8 r n true false := M.old.header.trans_le
    ((Nat.le_add_right _ _).trans (L false))
  have gap : here 8 r n true false+cols r n≤here 8 r n true true := by
    simp [here]
  have endAt := (U' true).trans high
  have count := U' true
  obtain ⟨v,k,run,fee,fw,save⟩ :=
    tables_exec U.rows U.cols hb' f gap (endAt.trans (by omega))
  have low (a : Word b) (ha : a.val<SlotsInit.stop r n) := save a (fun x=>.inl (ha.trans_le (L x)))
  have upper (a : Word b) (ha : TwinDual.start g h n false≤a.val) :=
    save a (fun x=>.inr ((U' x).trans ha))
  have lo : 1<SlotsInit.stop r n := M.old.header.trans_le (Nat.le_add_right _ _)
  have rows : v.mem (word b 0)=word b r :=
    (low _ (by rw [word_exact (Nat.two_pow_pos b)];omega)).trans U.rows
  have cols' : Header v n :=
    (low _ (by rw [word_exact (hb'.trans Nat.lt_two_pow_self)];omega)).trans U.cols
  have hn : n+2<2^b := by unfold Seed.cols at count;omega
  obtain ⟨w,go,same,_,_,_,hd,hl⟩ := Height.exec rows cols' pow hn hb'
  rw [←ph] at hd hl
  have W : Cold.Enter.Bare P B w H hb (ident r n) := by
    refine ⟨M,(congrFun same _).trans rows,(congrFun same _).trans cols',?_,?_,?_,U.current⟩
    · intro x
      change Suspended e (CrossBlock.permute (Equiv.refl _) (B.cache x)) w _ _ _ _
      rw [unpermute _ (clean x)]
      exact (U.live x).frame (fun a h _=>(congrFun same a).trans (upper a ((M.start_le x).trans h)))
    · intro x
      apply tag_frame (U.image x)
      have bnd := (SlotsInit.bounds x r n).2
      unfold SlotsInit.inv
      exact fun a _ h=>(congrFun same a).trans (low a (by omega))
    · intro x
      refine ⟨((U' x).trans high).trans (by omega),?_⟩
      intro i
      rw [same]
      exact fw x i
  obtain ⟨t,E,_,ready,fr⟩ := Cold.Meta.exec M W.cols W.rows hl hd text
  have T := Cold.Enter.activate W ready fr
  obtain ⟨y,last,mem,_,_,_,depth,lanes⟩ := Height.exec T.rows T.cols pow hn hb'
  rw [←ph] at depth lanes
  refine ⟨y,_,.seq run (.seq go (.seq E last)),?_,T.keep (fun x _=>congrFun mem x),depth,lanes,?_⟩
  · unfold configFee;omega
  · intro a ha
    rw [mem]
    rcases ha with x|x
    · exact (Cold.Enter.below M fr a x).trans ((congrFun same a).trans (low a x))
    · have hh : TwinDual.start g h n false≤a.val := by omega
      exact (Cold.Enter.above M fr a hh).trans ((congrFun same a).trans (upper a hh))

end WMI.PivotCache.Rebase.Register.Packet

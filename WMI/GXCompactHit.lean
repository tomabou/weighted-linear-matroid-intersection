import WMI.GXCompactPage

/-! # Real compact success: search, two oriented numerical pivots, signed edits and next cursor -/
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
variable {ℓ N : ℕ} [DecidableEq E] [DecidableEq F]
set_option maxHeartbeats 2600000


theorem hit (U : Page P H hb π σ perm ℓ y j f u B s)
    (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n H perm) H)
    (fits : P.Fits n b)
    (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (width : ptr (P.tier (q+25)) n < 2^b) (lanes : 2^H≤n+2)
    (text : (VBank.period P probe).span<2^b)
    (step : u.Commit z cap es) :
    let live := answer (u.liveEntry D.lo).tape
    let l := Stage.Receipt.left (u,cap,es)
    let r' := Stage.Receipt.right (u,cap,es)
    ∃ T t ops moves v k, Exec (VBank.period P probe) s (ops+moves) t ∧
      t.reg 170=word b 0 ∧ Exec (winning P.reserve y j) t k v ∧
      ops ≤ TwinDual.Generic.parserFee D+1 ∧
      ((moves+1:ℕ):ℝ)≤TwinDual.budget P B r n H 8 l.length+(l.length:ℝ)*VBank.upkeep P r n ∧
      k≤P.reserve+67+53*live.length+Register.cost P.reserve y j .win ∧
      Page P H hb π σ perm ℓ y j (Edit.flag u f live) z T v ∧ Wall P n r s v ∧
      (v.reg 141).val=u.q.nextCursor D.lo live ∧ D.lo<(v.reg 141).val ∧
      (∀ x, quantity x (u.liveEntry D.lo).tape + z.potential (v.reg 141).val x≤u.potential D.lo x) ∧
      ∃ base extra, moves=base+extra ∧
        Replay P σ σ (VBank.Z P r n H perm) H 8 B l r' T base ∧
        extra≤l.length*VBank.upkeep P r n ∧
        (∀ x, liveCount T x=(liveCount B x+l.length)%blockSize r) := by
  intro live l r'
  have sp := U.live.axes.room.old
  have hr := sp.pos
  have hn := sp.rank
  have q₀ := D.bounds
  have lease : P.cell n+5+(n+r+r) ≤ D.first := S.marks
  have port := D.start
  have fits₀ : P.cell n+4<2^b := by omega
  obtain ⟨T,t,ops,moves,go,_,parse,paid,I,sl,A,K,mask,flag,exactCursor,progress,within,cur,pay,ret,
    base,extra,clock,pivots,fee,counts⟩ :=
    VBank.Generic.period_hit_metered U.live fits U.slack U.aligned D S U.mark step lanes
      (by omega) text
  have old := VBank.top_cell P sp
  have lim := tape_low r n
  have top : stop (VBank.Z P r n H perm) q H≤VBank.top P n :=
    VBank.axes_top I.axes.room lanes
  have bot : Seed.limit r n≤stop (VBank.Z P r n H perm) q H :=
    (Nat.le_add_right _ _).trans I.axes.room.slots_low
  have addr : 1<keybase r n := by unfold keybase First.layout;dsimp;omega
  have frozen : t.mem (word b (P.cell n+4))=word b u.state.deficit := by
    have h := word_exact fits₀
    rw [ret.2 _ (by rw [h];omega) (by rw [h];omega) (.inr h.ge) (by unfold maskStart;omega)]
    exact U.output.image
  have next := U.stamp.hit hr step
  have cap := U.stamp.safe hr hn width step.1
  have fit := R.headroom L
  obtain ⟨v,k,update,bill,output,keys,low,fr⟩ :=
    continued (y:=y) (j:=j) sp U.stamp.aligned U.stamp.length (U.stamp.paid hr)
      (by omega) (next.paid hr) (by omega) cap I.axes.rows I.axes.cols frozen step D K ret.1 U.keys
  have wall : Wall P n r s v := by
    intro x hx
    apply (fr _ (by omega) (by omega) (.inl (by omega))).trans
    rcases hx with h|h|h
    · exact ret.1 _ (by omega)
    · exact ret.1 _ h.2
    · exact ret.2 _ h.1 (by omega) (.inl h.2) (.inl (by unfold maskStart;omega))
  have packed := keep_price (t:=v) I.axes
    (fun _ _ _ => fr _ (by omega) (by omega) (.inl (by omega)))
  have fresh := keep_factors I sl lanes (by omega) packed
    (fun _ _ _ => fr _ (by omega) (by omega) (.inl (by omega)))
  have marked : Mark.Generic.Image (σ:=σ) v (maskStart P n) z := by
    apply mask.frame (by unfold maskStart;omega)
    intro a ha hb
    unfold maskStart at ha hb
    exact fr _ (by omega) (.inr (by omega)) (.inl (by omega))
  have sync : liveCount T false=liveCount T true := by
    rw [counts false,counts true,U.synced]
  have page : Page P H hb π σ perm ℓ y j (Edit.flag u f live) z T v := by
    refine ⟨fresh,sl,sync,A,next,by rw [low];exact output,by rw [low];exact cur,
      by rw [low];exact within,?_,marked,keys,U.wages.transfer wall U.stamp step.same_tags (by omega)⟩
    rw [output.args.deficit]
    have := next.clock.2.1
    exact word_exact (show z.state.deficit < 2^b by have := I.axes.room.rfit;omega)
  exact ⟨T,t,ops,moves,v,k,go,flag,update,parse,paid,bill,page,wall,low.trans exactCursor,
    by rw [low];exact progress,by rw [low];exact pay,base,extra,clock,pivots,fee,counts⟩

end WMI.PivotCache.Rebase.Register.Generic

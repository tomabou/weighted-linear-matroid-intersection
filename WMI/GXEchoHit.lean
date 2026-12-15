import WMI.GXEchoPeriod

/-! # Real compact success: search, two oriented numerical pivots, signed edits and next cursor -/
namespace WMI.PivotCache.Rebase.Register.Generic.Echo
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
    (G : Guard P H hb π u perm B s)
    (D : Delivery (n:=n) P probe s u)
    (S : TwinDual.Generic.Reserved D (PlaceFixed.layout P r n H perm) H)
    (fits : P.Fits n b)
    (R : Range r N d b) (L : ℓ+1≤lengthBits r N d)
    (width : ptr (P.tier (q+25)) n < 2^b) (lanes : 2^H≤n+2)
    (text : (period P probe).span<2^b)
    (step : u.Commit z cap es) :
    let live := answer (u.liveEntry D.lo).tape
    let l := Stage.Receipt.left (u,cap,es)
    ∃ T t ops moves v k, Exec (period P probe) s (ops+moves) t ∧
      t.reg 170=word b 0 ∧ Exec (winning P.reserve y j) t k v ∧
      ops ≤ TwinDual.Generic.parserFee D+1 ∧
      ((moves+1:ℕ):ℝ)≤TwinDual.budget P B r n H 8 l.length+(l.length:ℝ)*(VBank.upkeep P r n +
          ReverseMirror.Place.syncFee P r)+
          (((liveCount B true+l.length)/blockSize r:ℕ):ℝ)*ReverseMirror.rebuildFee q h r (Seed.cols r n) H ∧
      k≤P.reserve+67+53*live.length+Register.cost P.reserve y j .win ∧
      Page P H hb π σ perm ℓ y j (Edit.flag u f live) z T v ∧ Fence P n r s v ∧
      Guard P H hb π z perm T v ∧
      (v.reg 141).val=u.q.nextCursor D.lo live ∧ D.lo<(v.reg 141).val ∧
      (∀ x, quantity x (u.liveEntry D.lo).tape + z.potential (v.reg 141).val x≤u.potential D.lo x) ∧
      (∀ x, liveCount T x=(liveCount B x+l.length)%blockSize r) := by
  intro live l
  obtain ⟨ρ,J,_,O⟩ := G
  have sp := U.live.axes.room.old
  have hr := sp.pos
  have hn := sp.rank
  have q₀ := D.bounds
  have lease : P.cell n+5+(n+r+r) ≤ D.first := S.marks
  have port := D.start
  have fits₀ : P.cell n+4<2^b := by omega
  obtain ⟨T,t,ops,moves,go,_,parse,paid,I,sl,A,K,mask,flag,exactCursor,progress,within,cur,pay,ret,
    _,_,_,_,_,_,_,_,_,counts⟩ :=
    period_hit_metered J fits U.slack U.aligned D S U.mark step lanes
      (by omega) text
  have old := VBank.top_cell P sp
  have high := ReverseMirror.Place.top_cell P sp
  have lim := tape_low r n
  have top : stop (VBank.Z P r n H perm) q H≤VBank.top P n :=
    VBank.axes_top I.primal.axes.room lanes
  have bot : Seed.limit r n≤stop (VBank.Z P r n H perm) q H :=
    (Nat.le_add_right _ _).trans I.primal.axes.room.slots_low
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
      (by omega) (next.paid hr) (by omega) cap I.primal.axes.rows I.primal.axes.cols frozen step D K ret.1 U.keys
  have more : VBank.top P n≤PlaceFixed.slabBase P n 5 := by
    unfold VBank.top PlaceFixed.slabBase;omega
  have wall : Fence P n r s v := by
    intro x hx
    apply (fr _ (by omega) (by omega) (.inl (by omega))).trans
    rcases hx with h|h
    · exact ret.1 _ (by omega)
    · have lt : ReverseMirror.Place.top P n≤x.val := by
        unfold ReverseMirror.Place.top PlaceFixed.slabBase at *
        omega
      exact ret.2 _ lt (by omega) (.inl h.2) (.inl (by unfold maskStart;omega))
  have wages : Wages z n v := by
    intro j
    have A := U.stamp.aligned.normal.1 j
    have L := U.stamp.length
    have hx : (First.layout r n).wt+u.p.tag (.inl j)<keybase r n := by
      unfold keybase First.layout;dsimp;omega
    rw [step.same_tags,wall _ (.inl (by rw [word_exact (by omega)];exact hx))]
    exact U.wages j
  have packed := keep_price (t:=v) I.primal.axes
    (fun _ _ _ => fr _ (by omega) (by omega) (.inl (by omega)))
  have fresh := keep I sl lanes (by omega) packed
    (fun _ _ _ => fr _ (by omega) (by omega) (.inl (by omega)))
  have marked : Mark.Generic.Image (σ:=σ) v (maskStart P n) z := by
    apply mask.frame (by unfold maskStart;omega)
    intro a ha hb
    unfold maskStart at ha hb
    exact fr _ (by omega) (.inr (by omega)) (.inl (by omega))
  have sync : liveCount T false=liveCount T true := by
    rw [counts false,counts true,U.synced]
  have page : Page P H hb π σ perm ℓ y j (Edit.flag u f live) z T v := by
    refine ⟨fresh.primal,sl,sync,A,next,by rw [low];exact output,by rw [low];exact cur,
      by rw [low];exact within,?_,marked,keys,wages⟩
    rw [output.args.deficit]
    have := next.clock.2.1
    exact word_exact (show z.state.deficit < 2^b by have := I.primal.axes.room.rfit;omega)
  exact ⟨T,t,ops,moves,v,k,go,flag,update,parse,paid,bill,page,wall,⟨ρ,fresh,sl,O.commit step hr⟩,low.trans exactCursor,
    by rw [low];exact progress,by rw [low];exact pay,counts⟩

end WMI.PivotCache.Rebase.Register.Generic.Echo

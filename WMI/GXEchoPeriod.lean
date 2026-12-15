import WMI.GXEchoFrame
namespace WMI.PivotCache.Rebase.Register.Generic.Echo
open WMI.PivotCache.ReverseMirror WMI.PivotCache.ReverseMirror.Place
open WMI.PivotCache.TwinDual
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
open WMI.PivotCache.Seed WMI.PivotCache.Twin.Journal WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Engines side Book Pins)
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
variable {E F : Type} [Field F] {b q r n H g h d i cap : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b}
  {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {ρ : Equiv.Perm (Fin r)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {z u u' : Stage c E E}
  {σ : E ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)}
  {es : List Event} {probe : Cmd}

variable [DecidableEq F] [DecidableEq E]
private theorem stream_shape (hc : u.Commit u' cap es) (hr : 0<r) {lo ptr out : ℕ}
    (cur : u.q.Cursor lo) {v : State b}
    (inp : Parser.Input v ptr out (answer (u.liveEntry lo).tape))
    {ps : List Stack.Exchange} (parse : Stack.exchanges (answer (u.liveEntry lo).tape)=some ps) :
    out+4*(u.q.stream₀ ps).length<2^b ∧
    Stage.Receipt.left (u,cap,es)=u.q.stream₀ ps ∧
    Stage.Receipt.right (u,cap,es)=u.q.stream₁ ps := by
  have full : Stack.exchanges es=some ps := by
    rw [(u.live_total hr cur hc.1).2.2,Stack.exchanges,Frozen.dark_read]
    exact parse
  have any : es.any (fun e => Search.cost e == .win)=true := by simpa using hc.2.1
  refine ⟨?_,by simp [Stage.Receipt.left,any,full],by simp [Stage.Receipt.right,any,full]⟩
  obtain ⟨ys,old,wide,_⟩ := hc.width hr
  have hh := Option.some.inj (old.symm.trans full)
  subst ys
  have hist := Parser.read_exchanges parse
  obtain ⟨_,_,_,_,endInfo,_⟩ := Parser.execution inp (by rw [hist];simp)
  rw [hist] at endInfo
  have depth : (Stack.back ps.reverse).length≤(answer (u.liveEntry lo).tape).length := endInfo.2.2.1
  exact lt_of_le_of_lt (Nat.add_le_add_left (by omega : 4*(u.q.stream₀ ps).length≤
    (answer (u.liveEntry lo).tape).length) _) inp.high

def period (P : Engines e η g h) (probe : Cmd) :=
  Cmd.seq (.seq (capsule P probe) Parser.command) (.branch 170
    (boundary P 8) (Place.play P))

def RetainedAbove (D : Delivery (n:=n) P probe s u) (t : State b) :=
  (∀ a : Word b, a.val<Seed.limit r n → t.mem a=s.mem a) ∧
  (∀ a : Word b, Place.top P n≤a.val → a.val<D.first →
    (a.val≤P.cell n ∨ P.cell n+4≤a.val) →
    (a.val<maskStart P n ∨ maskStart P n+(n+r+r)≤a.val) → t.mem a=s.mem a)

theorem period_hit_metered (I : ReverseMirror.Place.Live P B s H hb perm ρ) (width : P.Fits n b) (sl : B.slack)
    (C : Twin.Aligned π σ σ B u)
    (D : Delivery (n:=n) P probe s u) (S : TwinDual.Generic.Reserved D (VBank.Z P r n H perm) H)
    (old : WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) s (maskStart P n) u) (hc : u.Commit u' cap es)
    (hL : 2^H≤n+2) (memFit : P.cell n≤2^b) (text : (period P probe).span<2^b) :
    let l := Stage.Receipt.left (u,cap,es)
    let r' := Stage.Receipt.right (u,cap,es)
    ∃ T t ops moves, Exec (period P probe) s (ops+moves) t ∧
      RAM.run (compile (period P probe)) (ops+moves+1) (word b 0) s=some t ∧
      ops≤TwinDual.Generic.parserFee D+1 ∧
      ((moves+1:ℕ):ℝ)≤TwinDual.budget P B r n H 8 l.length+(l.length:ℝ)*(VBank.upkeep P r n+syncFee P r)+
        (((liveCount B true+l.length)/blockSize r:ℕ):ℝ)*rebuildFee q h r (cols r n) H ∧
      ReverseMirror.Place.Live P T t H hb perm ρ ∧ T.slack ∧
      Twin.Aligned π σ σ T u' ∧
      Ticket D t ∧ WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) t (maskStart P n) u' ∧
      t.reg 170=word b 0 ∧
      (t.reg 141).val=u.q.nextCursor D.lo (answer (u.liveEntry D.lo).tape) ∧
      D.lo<(t.reg 141).val ∧ (t.reg 141).val≤r ∧ u'.q.Cursor (t.reg 141).val ∧
      (∀ x, quantity x (u.liveEntry D.lo).tape + u'.potential (t.reg 141).val x≤u.potential D.lo x) ∧
      RetainedAbove D t ∧
      ∃ base extra mirror resets, moves=base+extra+mirror ∧
        Replay P σ σ (VBank.Z P r n H perm) H 8 B l r' T base ∧
        extra≤l.length*VBank.upkeep P r n ∧
        Bank.Counter (blockSize r) (liveCount B true+l.length) resets (liveCount T true) ∧
        mirror≤l.length*syncFee P r+resets*rebuildFee q h r (cols r n) H ∧
        (∀ x, liveCount T x=(liveCount B x+l.length)%blockSize r) := by
  intro l r' 
  obtain ⟨v,k,prep,preBound,V,Ti,inp,labels,rows,li,ri,kept,marks⟩ := TwinDual.Generic.prepared I.primal.axes C D S old hc.1
  have hQ := D.bounds.1
  have rawSep : stop (VBank.Z P r n H perm) q H≤D.first := S.below.trans (by have := D.room;omega)
  have sep := rawSep.trans hQ
  have L₀ := parser_bank (x:=false) V sep C.left C.tags
  have R₀ := parser_bank (x:=true) V sep C.right C.tags
  obtain ⟨_,w,j,ps,_,_,parse,_,run,toll,frame,flag,count,Q,_,nextExact,progress,within,next,pay,lhs,rhs⟩ :=
    hc.machine I.primal.axes.room.old.pos D.cur inp L₀ R₀ labels rows li ri
  have W := keep_below V (fun z hz => frame z (Or.inl (hz.trans_le sep)))
  obtain ⟨fit,fst,snd⟩ := stream_shape hc I.primal.axes.room.old.pos D.cur inp parse
  have dLo : P.cell n≤D.first := by have := D.room;omega
  have hiTop : Place.top P n≤P.cell n := (Nat.le_add_right _ _).trans (Place.top_cell P I.primal.axes.room.old)
  have G : Place.Band P b n D.queue (4*(u.q.stream₀ ps).length) := ⟨(hiTop.trans dLo).trans hQ,fit⟩
  have loCopy (a : Word b) (lo : stop (VBank.Z P r n H perm) q H≤a.val)
      (hi : a.val<P.cell n) : w.mem a=s.mem a :=
    (frame a (Or.inl (hi.trans_le (dLo.trans hQ)))).trans
      (kept.2 a lo (hi.trans_le dLo) (Or.inl hi.le) (Or.inl (hi.trans_le (Nat.le_add_right _ _))))
  have fresh := keep I sl hL memFit W loCopy
  have K : Pins w r n D.queue (4*(u.q.stream₀ ps).length) :=
    ⟨(Parser.command_pins run 102 (by simp)).trans rows,
      (Parser.command_pins run 163 (by simp)).trans inp.base,by rw [←count,word_round],
      (Parser.command_pins run 178 (by simp)).trans li,(Parser.command_pins run 179 (by simp)).trans ri⟩
  have pc := text
  simp only [period,Cmd.span] at pc
  obtain ⟨t,T,k₀,extra,mirror,resets,playGo,replay,charge,ctr,mir,W',sl',frame',_,ret⟩ :=
    Place.play_exec fresh width sl K G Q hL memFit (by omega)
  let moves := k₀+extra+mirror
  have go : Exec (period P probe) s (k+j+1+moves) t := by
    rw [Nat.add_assoc (k+j) 1 moves]
    exact .seq (.seq prep run) (.no flag playGo)
  have bill := replay.quotient I.primal.axes.room.old.pos sl
  have add : (extra:ℝ)≤((u.q.stream₀ ps).length:ℝ)*VBank.upkeep P r n := by exact_mod_cast charge
  have addM : (mirror:ℝ)≤((u.q.stream₀ ps).length:ℝ)*syncFee P r+
      (((liveCount B true+(u.q.stream₀ ps).length)/blockSize r:ℕ):ℝ)*rebuildFee q h r (cols r n) H := by
    rw [ctr.div]
    exact_mod_cast mir
  have bgt : ((moves+1:ℕ):ℝ)≤TwinDual.budget P B r n H 8 (u.q.stream₀ ps).length+
      ((u.q.stream₀ ps).length:ℝ)*(VBank.upkeep P r n+syncFee P r)+
      (((liveCount B true+(u.q.stream₀ ps).length)/blockSize r:ℕ):ℝ)*rebuildFee q h r (cols r n) H := by
    unfold moves
    unfold TwinDual.budget
    push_cast
    nlinarith only [bill,add,addM]
  obtain ⟨v₀,v₁⟩ := replay.layouts C.left C.right
  have C' : Twin.Aligned π σ σ T u' :=
    ⟨by rw [hc.same_tags];exact C.tags,lhs.symm ▸ v₀,rhs.symm ▸ v₁⟩
  have newTicket : Ticket D t := Ti.frame (fun a low hi =>
    (frame' a (Or.inr (Or.inr (by omega)))).trans
      (frame a (Or.inl (hi.trans_le inp.low))))
  have newMark : WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) t (maskStart P n) u' := by
    have place := D.bounds
    refine (marks u' hc).frame (S.marks.trans (place.1.trans ((Nat.le_add_right _ _).trans place.2.le))) ?_
    intro a lo hi
    exact (frame' a (Or.inr (Or.inr ((hiTop.trans (Nat.le_add_right _ _)).trans lo)))).trans
      (frame a (Or.inl (hi.trans_le (S.marks.trans hQ))))
  have finalFrame : RetainedAbove D t := by
    have oldTop : stop (VBank.Z P r n H perm) q H≤Place.top P n :=
      (reverse_before I.primal.axes.room hL).trans (by unfold Place.start Place.top PlaceFixed.slabBase;omega)
    refine ⟨?_,?_⟩
    · intro a ha
      have inner : Seed.limit r n≤SlotsInit.stop r n := by
        obtain ⟨a,b⟩ := SlotsInit.bounds false r n
        omega
      have lo := inner.trans I.primal.axes.room.slots_low
      exact (frame' a (Or.inl ha)).trans ((frame a (Or.inl (ha.trans_le (lo.trans sep)))).trans (kept.1 a ha))
    · intro a lo hi away away'
      exact (frame' a (Or.inr (Or.inr lo))).trans ((frame a (Or.inl (hi.trans_le hQ))).trans (kept.2 a (oldTop.trans lo) hi away away'))
  refine ⟨T,t,k+j+1,moves,go,go.run_compile text,?_,?_,W',sl',C',newTicket,newMark,
    ret.2.trans flag,?_,?_,?_,?_,?_,finalFrame,?_⟩
  · unfold TwinDual.Generic.parserFee
    omega
  · dsimp only [l];rw [fst];exact bgt
  · rw [ret.1];exact nextExact
  · rw [ret.1];exact progress
  · rw [ret.1];exact within
  · rw [ret.1];exact next
  · rw [ret.1];exact pay
  · dsimp only [l,r'];rw [fst,snd]
    obtain ⟨_,_,left,right,_⟩ := replay.bill I.primal.axes.room.old.pos sl
    refine ⟨k₀,extra,mirror,resets,rfl,replay,charge,ctr,mir,?_⟩
    intro x
    cases x
    · exact left.mod.symm
    · exact right.mod.symm

end WMI.PivotCache.Rebase.Register.Generic.Echo

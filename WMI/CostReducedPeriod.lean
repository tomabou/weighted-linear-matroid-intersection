import WMI.PivotTwinVMetered
import WMI.CostReducedPeriodPrepare
import WMI.PivotTwinDualStepBill

/-! A parsed live search suffix reaches the actual dual-view numerical
queue on success, and commits both directions on exhaustion. -/
namespace WMI.PivotCache.TwinDual.VBank.Generic
open WMI.PivotCache.TwinDual WMI.PivotCache.TwinDual.VBank
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
open WMI.PivotCache.Seed WMI.PivotCache.Twin.Journal WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Engines side Book Pins)
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
variable {E F : Type} [Field F] {b q r n H g h d i cap : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b}
  {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u u' : Stage c E E}
  {σ : E ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)}
  {es : List Event} {probe : Cmd}

variable [DecidableEq F] [DecidableEq E]

omit [DecidableEq F] in
def RetainedAbove (D : Delivery (n:=n) P probe s u) (t : State b) :=
  (∀ a : Word b, a.val<Seed.limit r n → t.mem a=s.mem a) ∧
  (∀ a : Word b, top P n≤a.val → a.val<D.first →
    (a.val≤P.cell n ∨ P.cell n+4≤a.val) →
    (a.val<maskStart P n ∨ maskStart P n+(n+r+r)≤a.val) → t.mem a=s.mem a)

omit [DecidableEq F] in
private theorem factors (I : Live P B s H hb perm) (sl : B.slack)
    (L : 2^H≤n+2) (fit : P.cell n≤2^b)
    (A : Present P (Z P r n H perm) B t H hb)
    (fr : ∀ a : Word b, stop (Z P r n H perm) q H≤a.val → a.val<P.cell n → t.mem a=s.mem a) :
    Live P B t H hb perm := by
  let R := I.axes.room
  refine ⟨A,?_⟩
  intro x j i a
  let ds := ReverseV.stride r q H
  have hj : j.val < (B.cache x).history.length := by simpa only [CrossBlock.permute_length] using j.isLt
  have count := sl x
  unfold blockSize at count
  have rN := Nat.sqrt_le_self r
  have k : j.val≤r := by omega
  have kFit : (j.val/(2^H))*q+q≤ds := ReverseV.slot_bound k
  have hb := (e a).isLt
  have h := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have hc : addr P n x+(cols r n)*ds≤P.cell n := by
    have q := PlaceFixed.vTranspose_fits (H:=H) R.old
    have k := PlaceFixed.slab_limit P R.old
    change cols r n*ds≤PlaceFixed.slabWidth _ _ at q
    unfold addr PlaceFixed.slabBase at k ⊢
    cases x <;> simp [slot] at * <;> omega
  have lo := after R L x
  have hf : addr P n x+i.val*ds+(j.val/(2^H))*q+(e a).val<P.cell n := by omega
  have bound := word_exact (b:=b) (hf.trans_le fit)
  rw [hit,RowMajor.slot_word]
  change _ ↔ _
  rw [fr _ (by rw [bound];omega) (by rw [bound];exact hf)]
  simpa only [hit,RowMajor.slot_word] using I.factor x j i a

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
  have any : es.any (fun e => cost e == .win)=true := by simpa using hc.2.1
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

theorem period_hit_metered (I : Live P B s H hb perm) (width : P.Fits n b) (sl : B.slack)
    (C : Twin.Aligned π σ σ B u)
    (D : Delivery (n:=n) P probe s u) (S : WMI.PivotCache.TwinDual.Generic.Reserved D (Z P r n H perm) H)
    (old : WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) s (maskStart P n) u) (hc : u.Commit u' cap es)
    (hL : 2^H≤n+2) (memFit : P.cell n≤2^b) (text : (period P probe).span<2^b) :
    let l := Stage.Receipt.left (u,cap,es)
    let r' := Stage.Receipt.right (u,cap,es)
    ∃ T t ops moves, Exec (period P probe) s (ops+moves) t ∧
      RAM.run (compile (period P probe)) (ops+moves+1) (word b 0) s=some t ∧
      ops≤WMI.PivotCache.TwinDual.Generic.parserFee D+1 ∧
      ((moves+1:ℕ):ℝ)≤budget P B r n H 8 l.length+(l.length:ℝ)*upkeep P r n ∧
      Live P T t H hb perm ∧ T.slack ∧
      Twin.Aligned π σ σ T u' ∧
      Ticket D t ∧ WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) t (maskStart P n) u' ∧
      t.reg 170=word b 0 ∧
      (t.reg 141).val=u.q.nextCursor D.lo (answer (u.liveEntry D.lo).tape) ∧
      D.lo<(t.reg 141).val ∧ (t.reg 141).val≤r ∧ u'.q.Cursor (t.reg 141).val ∧
      (∀ x, quantity x (u.liveEntry D.lo).tape + u'.potential (t.reg 141).val x≤u.potential D.lo x) ∧
      RetainedAbove D t ∧
      ∃ base extra, moves=base+extra ∧
        Replay P σ σ (Z P r n H perm) H 8 B l r' T base ∧
        extra≤l.length*upkeep P r n ∧
        (∀ x, liveCount T x=(liveCount B x+l.length)%blockSize r) := by
  intro l r' 
  obtain ⟨v,k,prep,preBound,V,Ti,inp,labels,rows,li,ri,kept,marks⟩ := WMI.PivotCache.TwinDual.Generic.prepared I.axes C D S old hc.1
  have hQ := D.bounds.1
  have rawSep : stop (Z P r n H perm) q H≤D.first := S.below.trans (by have := D.room;omega)
  have sep := rawSep.trans hQ
  have L₀ := parser_bank (x:=false) V sep C.left C.tags
  have R₀ := parser_bank (x:=true) V sep C.right C.tags
  obtain ⟨_,w,j,ps,_,_,parse,_,run,toll,frame,flag,count,Q,_,nextExact,progress,within,next,pay,lhs,rhs⟩ :=
    hc.machine I.axes.room.old.pos D.cur inp L₀ R₀ labels rows li ri
  have W := keep_below V (fun z hz => frame z (Or.inl (hz.trans_le sep)))
  obtain ⟨fit,fst,snd⟩ := stream_shape hc I.axes.room.old.pos D.cur inp parse
  have dLo : P.cell n≤D.first := by have := D.room;omega
  have hiTop : top P n≤P.cell n := (Nat.le_add_right _ _).trans (top_cell P I.axes.room.old)
  have oldTop := axes_top I.axes.room hL
  have G : VBank.Band P b n D.queue (4*(u.q.stream₀ ps).length) := ⟨(hiTop.trans dLo).trans hQ,fit⟩
  have fresh : Live P B w H hb perm := factors I sl hL memFit W
    (fun a lo hi => (frame a (Or.inl (hi.trans_le (dLo.trans hQ)))).trans
      (kept.2 a lo (hi.trans_le dLo) (Or.inl hi.le) (Or.inl (hi.trans_le (Nat.le_add_right _ _)))))
  have K : Pins w r n D.queue (4*(u.q.stream₀ ps).length) :=
    ⟨(Parser.command_pins run 102 (by simp)).trans rows,
      (Parser.command_pins run 163 (by simp)).trans inp.base,by rw [←count,word_round],
      (Parser.command_pins run 178 (by simp)).trans li,(Parser.command_pins run 179 (by simp)).trans ri⟩
  have pc := text
  simp only [period,Cmd.span] at pc
  obtain ⟨t,T,k₀,extra,playGo,replay,charge,W',sl',frame',_,ret⟩ :=
    VBank.play_exec fresh width sl K G Q hL memFit (by omega)
  let moves := k₀+extra
  have go : Exec (period P probe) s (k+j+1+moves) t := by
    rw [Nat.add_assoc (k+j) 1 moves]
    exact .seq (.seq prep run) (.no flag playGo)
  have bill := replay.quotient I.axes.room.old.pos sl
  have add : (extra:ℝ)≤((u.q.stream₀ ps).length:ℝ)*upkeep P r n := by exact_mod_cast charge
  have bgt : ((moves+1:ℕ):ℝ)≤budget P B r n H 8 (u.q.stream₀ ps).length+
      ((u.q.stream₀ ps).length:ℝ)*upkeep P r n := by
    unfold moves
    unfold budget
    push_cast
    linarith only [bill,add]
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
    have oldTop := axes_top I.axes.room hL
    refine ⟨?_,?_⟩
    · intro a ha
      have inner : Seed.limit r n≤SlotsInit.stop r n := by
        obtain ⟨a,b⟩ := SlotsInit.bounds false r n
        omega
      have lo := inner.trans I.axes.room.slots_low
      exact (frame' a (Or.inl ha)).trans ((frame a (Or.inl (ha.trans_le (lo.trans sep)))).trans (kept.1 a ha))
    · intro a lo hi away away'
      exact (frame' a (Or.inr (Or.inr lo))).trans ((frame a (Or.inl (hi.trans_le hQ))).trans (kept.2 a (oldTop.trans lo) hi away away'))
  refine ⟨T,t,k+j+1,moves,go,go.run_compile text,?_,?_,W',sl',C',newTicket,newMark,
    ret.2.trans flag,?_,?_,?_,?_,?_,finalFrame,?_⟩
  · unfold WMI.PivotCache.TwinDual.Generic.parserFee
    omega
  · dsimp only [l];rw [fst];exact bgt
  · rw [ret.1];exact nextExact
  · rw [ret.1];exact progress
  · rw [ret.1];exact within
  · rw [ret.1];exact next
  · rw [ret.1];exact pay
  · dsimp only [l,r'];rw [fst,snd]
    obtain ⟨_,_,left,right,_⟩ := replay.bill I.axes.room.old.pos sl
    refine ⟨k₀,extra,rfl,replay,charge,?_⟩
    intro x
    cases x
    · exact left.mod.symm
    · exact right.mod.symm


variable [Fintype E]

theorem period_miss (I : Live P B s H hb perm) (width : P.Fits n b) (sl : B.slack)
    (C : Twin.Aligned π σ σ B u)
    (D : Delivery (n:=n) P probe s u) (S : WMI.PivotCache.TwinDual.Generic.Reserved D (Z P r n H perm) H)
    (old : WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) s (maskStart P n) u) (hc : u.Restart u' cap es)
    (hL : 2^H≤n+2) (text : (period P probe).span<2^b) :
    ∃ t cpu, Exec (period P probe) s cpu t ∧
      RAM.run (compile (period P probe)) (cpu+1) (word b 0) s=some t ∧
      ((cpu+1:ℕ):ℝ)≤WMI.PivotCache.TwinDual.Generic.parserFee D+boundaryFee P r n H 8+2 ∧
      Live P B.clear t H hb perm ∧ B.clear.Empty ∧
      Twin.Aligned π σ σ B.clear u' ∧
      Ticket D t ∧ t.reg 170=word b 1 ∧ t.reg 141=word b 0 ∧ u'.q.Cursor (t.reg 141).val ∧
      RetainedAbove D t := by
  obtain ⟨v,k,prep,preBound,V,Ti,inp,_,_,_,_,kept,_⟩ := WMI.PivotCache.TwinDual.Generic.prepared I.axes C D S old hc.1
  have hQ := D.bounds.1
  have rawSep : stop (Z P r n H perm) q H≤D.first := S.below.trans (by have := D.room;omega)
  have sep := rawSep.trans hQ
  obtain ⟨_,w,j,run,toll,frame,flag,zero,next⟩ := hc.machine I.axes.room.old.pos D.cur inp
  have W := keep_below V (fun z hz => frame z (Or.inl (hz.trans_le sep)))
  have pc := text
  simp only [period,Cmd.span] at pc
  obtain ⟨t,m,fl,_,fb,T,empty,frame',ctr⟩ := boundary_exec W width sl (PlaceFixed.key_slot P perm) (by omega)
  have nz : w.reg 170≠word b 0 := by
    rw [flag]
    have := inp.width
    exact wNonzero (by omega) (by decide)
  have go : Exec (period P probe) s (k+j+(1+m+1)) t := .seq (.seq prep run) (.yes nz fl)
  have newTicket : Ticket D t := Ti.frame (fun a lo hi =>
    (frame' a (Or.inr (S.below.trans (by omega)))).trans (frame a (Or.inl (hi.trans_le inp.low))))
  have finalFrame : RetainedAbove D t := by
    have oldTop := axes_top I.axes.room hL
    refine ⟨?_,?_⟩
    · intro a ha
      have inner : Seed.limit r n≤SlotsInit.stop r n := by
        obtain ⟨a,b⟩ := SlotsInit.bounds false r n
        omega
      have lo : Seed.limit r n≤start g h n false := inner.trans (I.axes.room.old.low false)
      exact (frame' a (Or.inl (ha.trans_le lo))).trans
        ((frame a (Or.inl (ha.trans_le (lo.trans ((I.axes.room.bankOrder false).trans
          ((I.axes.room.bankStop false).trans sep)))))).trans (kept.1 a ha))
    · intro a lo hi away away'
      exact (frame' a (Or.inr (oldTop.trans lo))).trans ((frame a (Or.inl (hi.trans_le hQ))).trans (kept.2 a (oldTop.trans lo) hi away away'))
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_,_,hl,hr',_⟩ := hc
  have C' : Twin.Aligned π σ σ B u' :=
    ⟨by rw [hp];exact C.tags,by rw [hl];exact C.left,by rw [hr'];exact C.right⟩
  refine ⟨t,_,go,go.run_compile text,?_,initial T empty,empty,C'.clear,newTicket,
    (ctr 170 (by decide)).trans flag,(ctr 141 (by decide)).trans zero,?_,finalFrame⟩
  · have a : ((k+j:ℕ):ℝ)≤WMI.PivotCache.TwinDual.Generic.parserFee D := by exact_mod_cast (show k+j≤WMI.PivotCache.TwinDual.Generic.parserFee D by unfold WMI.PivotCache.TwinDual.Generic.parserFee;omega)
    push_cast at a fb ⊢
    linarith only [a,fb]
  · rw [ctr 141 (by decide)]
    exact next

end WMI.PivotCache.TwinDual.VBank.Generic

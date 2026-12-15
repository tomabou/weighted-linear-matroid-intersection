import WMI.PivotTwinDualPrepare

/-! A parsed live search suffix reaches the actual dual-view numerical
queue on success, and commits both directions on exhaustion. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
open WMI.PivotCache.Seed WMI.PivotCache.Twin.Journal WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Engines side Book Pins)
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] {b q r n H g h d i kd cap : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {Z : Layout r n} {hb : 2^H≤b}
  {raw : Problem F r n} {M : Cost.Trace.Match raw d (i+1)} {u u' : Solver.Phase M}
  {es : List Event} {probe : Cmd}

def period (P : Engines e η g h) (kd : ℕ) (probe : Cmd) :=
  Cmd.seq (.seq (capsule P probe) Parser.command) (.branch 170 (boundary P kd) (play P kd))

variable [DecidableEq F]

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

theorem period_hit (I : Present P Z B s H hb) (width : P.Fits n b) (sl : B.slack)
    (C : Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B u)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H)
    (old : WMI.PivotCache.Rebase.Mark.Image s (maskStart P n) u) (hc : u.Commit u' cap es)
    (addr : Z.keys=Bank.ptr kd n) (text : (period P kd probe).span<2^b) :
    let l := Stage.Receipt.left (u,cap,es)
    let r' := Stage.Receipt.right (u,cap,es)
    ∃ T t ops moves, Exec (period P kd probe) s (ops+moves) t ∧
      RAM.run (compile (period P kd probe)) (ops+moves+1) (word b 0) s=some t ∧
      ops≤parserFee D+1 ∧
      Replay P finSumFinEquiv finSumFinEquiv Z H kd B l r' T moves ∧
      ((moves+1:ℕ):ℝ)≤budget P B r n H kd l.length ∧
      Present P Z T t H hb ∧ T.slack ∧
      Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv T u' ∧
      Ticket D t ∧ WMI.PivotCache.Rebase.Mark.Image t (maskStart P n) u' ∧
      t.reg 170=word b 0 ∧
      (t.reg 141).val=u.q.nextCursor D.lo (answer (u.liveEntry D.lo).tape) ∧
      D.lo<(t.reg 141).val ∧ (t.reg 141).val≤r ∧ u'.q.Cursor (t.reg 141).val ∧
      (∀ x, quantity x (u.liveEntry D.lo).tape + u'.potential (t.reg 141).val x≤u.potential D.lo x) ∧
      Retained D Z H t := by
  intro l r'
  obtain ⟨v,k,prep,preBound,V,Ti,inp,labels,rows,li,ri,kept,marks⟩ := prepared I C D S old hc.1
  have hQ := D.bounds.1
  have rawSep : stop Z q H≤D.first := S.below.trans (by have := D.room;omega)
  have sep := rawSep.trans hQ
  have L₀ := parser_bank (x:=false) V sep C.left C.tags
  have R₀ := parser_bank (x:=true) V sep C.right C.tags
  obtain ⟨_,w,j,ps,_,_,parse,_,run,toll,frame,flag,count,Q,_,nextExact,progress,within,next,pay,lhs,rhs⟩ :=
    hc.machine I.room.old.pos D.cur inp L₀ R₀ labels rows li ri
  have W := keep_below V (fun z hz => frame z (Or.inl (hz.trans_le sep)))
  obtain ⟨fit,fst,snd⟩ := stream_shape hc I.room.old.pos D.cur inp parse
  have G : Band Z q H b D.queue (4*(u.q.stream₀ ps).length) := ⟨sep,fit⟩
  have K : Pins w r n D.queue (4*(u.q.stream₀ ps).length) :=
    ⟨(Parser.command_pins run 102 (by simp)).trans rows,
      (Parser.command_pins run 163 (by simp)).trans inp.base,by rw [←count,word_round],
      (Parser.command_pins run 178 (by simp)).trans li,(Parser.command_pins run 179 (by simp)).trans ri⟩
  have pc := text
  simp only [period,Cmd.span] at pc
  obtain ⟨t,T,moves,playGo,_,W',sl',replay,frame',_,ret⟩ :=
    play_exec W width sl K G Q addr (by omega)
  have go : Exec (period P kd probe) s (k+j+1+moves) t := by
    rw [Nat.add_assoc (k+j) 1 moves]
    exact .seq (.seq prep run) (.no flag playGo)
  have bill := replay.quotient I.room.old.pos sl
  have bgt : ((moves+1:ℕ):ℝ)≤budget P B r n H kd (u.q.stream₀ ps).length := by
    unfold budget
    push_cast
    linarith only [bill]
  obtain ⟨v₀,v₁⟩ := replay.layouts C.left C.right
  have C' : Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv T u' :=
    ⟨by rw [hc.same_tags];exact C.tags,lhs.symm ▸ v₀,rhs.symm ▸ v₁⟩
  have newTicket : Ticket D t := Ti.frame (fun a low hi =>
    (frame' a (Or.inr (Or.inr (S.below.trans (by omega))))).trans
      (frame a (Or.inl (hi.trans_le inp.low))))
  have newMark : WMI.PivotCache.Rebase.Mark.Image t (maskStart P n) u' := by
    have place := D.bounds
    refine (marks u' hc).frame (S.marks.trans (place.1.trans ((Nat.le_add_right _ _).trans place.2.le))) ?_
    intro a lo hi
    exact (frame' a (Or.inr (Or.inr (S.below.trans (Nat.le_add_right _ _ |>.trans lo))))).trans
      (frame a (Or.inl (hi.trans_le (S.marks.trans hQ))))
  have finalFrame : Retained D Z H t := by
    refine ⟨?_,?_⟩
    · intro a ha
      have inner : Seed.limit r n≤SlotsInit.stop r n := by
        obtain ⟨a,b⟩ := SlotsInit.bounds false r n
        omega
      have lo := inner.trans I.room.slots_low
      exact (frame' a (Or.inl ha)).trans ((frame a (Or.inl (ha.trans_le (lo.trans sep)))).trans (kept.1 a ha))
    · intro a lo hi away away'
      exact (frame' a (Or.inr (Or.inr lo))).trans ((frame a (Or.inl (hi.trans_le hQ))).trans (kept.2 a lo hi away away'))
  refine ⟨T,t,k+j+1,moves,go,go.run_compile text,?_,?_,?_,W',sl',C',newTicket,newMark,
    ret.2.trans flag,?_,?_,?_,?_,?_,finalFrame⟩
  · unfold parserFee
    omega
  · dsimp only [l,r'];rw [fst,snd];exact replay
  · dsimp only [l];rw [fst];exact bgt
  · rw [ret.1];exact nextExact
  · rw [ret.1];exact progress
  · rw [ret.1];exact within
  · rw [ret.1];exact next
  · rw [ret.1];exact pay

theorem period_miss (I : Present P Z B s H hb) (width : P.Fits n b) (sl : B.slack)
    (C : Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B u)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H)
    (old : WMI.PivotCache.Rebase.Mark.Image s (maskStart P n) u) (hc : u.Restart u' cap es)
    (addr : Z.keys=Bank.ptr kd n) (text : (period P kd probe).span<2^b) :
    ∃ t cpu, Exec (period P kd probe) s cpu t ∧
      RAM.run (compile (period P kd probe)) (cpu+1) (word b 0) s=some t ∧
      ((cpu+1:ℕ):ℝ)≤parserFee D+boundaryFee P r n H kd+2 ∧
      Present P Z B.clear t H hb ∧ B.clear.Empty ∧
      Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B.clear u' ∧
      Ticket D t ∧ t.reg 170=word b 1 ∧ t.reg 141=word b 0 ∧ u'.q.Cursor (t.reg 141).val ∧
      Retained D Z H t := by
  obtain ⟨v,k,prep,preBound,V,Ti,inp,_,_,_,_,kept,_⟩ := prepared I C D S old hc.1
  have hQ := D.bounds.1
  have rawSep : stop Z q H≤D.first := S.below.trans (by have := D.room;omega)
  have sep := rawSep.trans hQ
  obtain ⟨_,w,j,run,toll,frame,flag,zero,next⟩ := hc.machine I.room.old.pos D.cur inp
  have W := keep_below V (fun z hz => frame z (Or.inl (hz.trans_le sep)))
  have pc := text
  simp only [period,Cmd.span] at pc
  obtain ⟨t,m,fl,_,fb,T,empty,frame',ctr⟩ := boundary_exec W width sl addr (by omega)
  have nz : w.reg 170≠word b 0 := by
    rw [flag]
    have := inp.width
    exact wNonzero (by omega) (by decide)
  have go : Exec (period P kd probe) s (k+j+(1+m+1)) t := .seq (.seq prep run) (.yes nz fl)
  have newTicket : Ticket D t := Ti.frame (fun a lo hi =>
    (frame' a (Or.inr (S.below.trans (by omega)))).trans (frame a (Or.inl (hi.trans_le inp.low))))
  have finalFrame : Retained D Z H t := by
    refine ⟨?_,?_⟩
    · intro a ha
      have inner : Seed.limit r n≤SlotsInit.stop r n := by
        obtain ⟨a,b⟩ := SlotsInit.bounds false r n
        omega
      have lo : Seed.limit r n≤start g h n false := inner.trans (I.room.old.low false)
      exact (frame' a (Or.inl (ha.trans_le lo))).trans
        ((frame a (Or.inl (ha.trans_le (lo.trans ((I.room.bankOrder false).trans
          ((I.room.bankStop false).trans sep)))))).trans (kept.1 a ha))
    · intro a lo hi away away'
      exact (frame' a (Or.inr lo)).trans ((frame a (Or.inl (hi.trans_le hQ))).trans (kept.2 a lo hi away away'))
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_,_,hl,hr',_⟩ := hc
  have C' : Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B u' :=
    ⟨by rw [hp];exact C.tags,by rw [hl];exact C.left,by rw [hr'];exact C.right⟩
  refine ⟨t,_,go,go.run_compile text,?_,T,empty,C'.clear,newTicket,
    (ctr 170 (by decide)).trans flag,(ctr 141 (by decide)).trans zero,?_,finalFrame⟩
  · have a : ((k+j:ℕ):ℝ)≤parserFee D := by exact_mod_cast (show k+j≤parserFee D by unfold parserFee;omega)
    push_cast at a fb ⊢
    linarith only [a,fb]
  · rw [ctr 141 (by decide)]
    exact next

end WMI.PivotCache.TwinDual

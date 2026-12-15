import WMI.PivotTwinJournal

/-!
The worker returns just a counted event stream and its clock.  This
controller parks the return values, reconstructs the bank addresses,
invokes the parser, and either applies the resulting pivot sequence or
flushes both dictionaries. All three journal words and the entire
accepted event stream survive for subsequent repricing.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut WMI.Search.Emit
variable {F : Type} [Field F] {b q r n g h lo k u p d cap base keys : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B T : Book F r n} {x : Bool} {P : Engines e η g h}
  {L R E : Type} {σ : L ≃ Fin (n+r)} {τ : R ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : Scale D₀ D₁} {A A' : Stage c L R}
  {es : List Event}


open Journal
variable [DecidableEq E] [DecidableEq F] {probe : Cmd} {ps : List Stack.Exchange}
  {v w : State b}

def Engines.period (P : Engines e η g h) (probe : Cmd) :=
  Cmd.seq (.seq (.seq probe (capture P)) Parser.command) (.branch 170 P.boundary P.play)

private theorem kept_stage (H : Present e B s hb g h)
    (D : Delivery (n:=n) P probe s A) (mark : Ticket D v)
    (inp : Parser.Input v D.tape D.queue (answer (A.liveEntry D.lo).tape))
    (fr : ∀ a : Word b, a.val < D.first → a.val ≤ P.cell n ∨ P.cell n+4 ≤ a.val →
        v.mem a=s.mem a)
    (post : Parser.Frame v w D.queue (answer (A.liveEntry D.lo).tape).length)
    (sa : Saved P w t r n) : Ticket D t ∧ Retained P s t r n D.first := by
  have sep := (P.region 0 H.space).1
  have room := D.room
  have before := D.bounds.1
  refine ⟨Kept.frame mark ?_,?_,?_⟩
  · intro z lo hi
    exact (sa z (.inr (.inr (by omega)))).trans (post z (.inl (hi.trans_le inp.low)))
  · intro z hz
    have lt : z.val < P.stop r n := hz.trans_le ((Nat.le_add_right _ _).trans (P.arrays H.space))
    exact (sa z (.inl hz)).trans ((post z (.inl (by omega))).trans (fr z (by omega) (by omega)))
  · intro z lo hi away
    exact (sa z (.inr (.inr lo))).trans ((post z (.inl (hi.trans_le before))).trans (fr z hi away))

private theorem shape' [DecidableEq L] [DecidableEq R]
    (hc : A.Commit A' cap es) (hr : 0 < r) (cur : A.q.Cursor lo)
    (inp : Parser.Input s p u (answer (A.liveEntry lo).tape))
    (parse : Stack.exchanges (answer (A.liveEntry lo).tape) = some ps) :
    u + 4*(A.q.stream₀ ps).length < 2^b ∧
    Stage.Receipt.left (A,cap,es) = A.q.stream₀ ps ∧
    Stage.Receipt.right (A,cap,es) = A.q.stream₁ ps := by
  have full : Stack.exchanges es = some ps := by
    rw [(A.live_total hr cur hc.1).2.2,Stack.exchanges,Frozen.dark_read]
    exact parse
  have any : es.any (fun e => cost e == .win) = true := by simpa using hc.2.1
  refine ⟨?_,by simp [Stage.Receipt.left,any,full],by simp [Stage.Receipt.right,any,full]⟩
  obtain ⟨ys,old,wide,_⟩ := hc.width hr
  have hh := Option.some.inj (old.symm.trans full)
  subst ys
  have hist := Parser.read_exchanges parse
  obtain ⟨_,_,_,_,out,_⟩ := Parser.execution inp (by rw [hist];simp)
  rw [hist] at out
  have depth : (Stack.back ps.reverse).length ≤ (answer (A.liveEntry lo).tape).length := out.2.2.1
  exact lt_of_le_of_lt (Nat.add_le_add_left (by omega : 4*(A.q.stream₀ ps).length ≤
      (answer (A.liveEntry lo).tape).length) _) inp.high

set_option maxHeartbeats 1500000 in
theorem periodHit [DecidableEq L] [DecidableEq R] (H : Present e B s hb g h)
    (width : P.Fits n b) (sl : B.slack) (C : Aligned π σ τ B A)
    (hc : A.Commit A' cap es) (D : Delivery (n:=n) P probe s A)
    (text : (P.period probe).span < 2^b) (hη : 0 ≤ η) :
    let a := Stage.Receipt.left (A,cap,es)
    let d := Stage.Receipt.right (A,cap,es)
    ∃ T t ops moves, Exec (P.period probe) s (ops+moves) t ∧
      RAM.run (compile (P.period probe)) (ops+moves+1) (word b 0) s = some t ∧
      ops ≤ D.read + 1 ∧
      Replay P σ τ B a d T moves ∧ (moves:ℝ) ≤ P.upper B a.length ∧
      Present e T t hb g h ∧ T.slack ∧ Aligned π σ τ T A' ∧
      Ticket D t ∧ t.reg 170 = word b 0 ∧ A'.q.Cursor (t.reg 141).val ∧
      (∀ x, quantity x (A.liveEntry D.lo).tape + A'.potential (t.reg 141).val x ≤ A.potential D.lo x) ∧
      Retained P s t r n D.first := by
  intro a d
  obtain ⟨v,k,hk,time,mark,inp,fr,labels,rows,left,right⟩ := D.stage H
  have hr := H.space.pos
  have high := (P.region 0 H.space).1
  have low := D.room
  have gap := D.bounds.1
  have V := H.saved (P:=P) (t:=v) (fun z hz => fr z (by omega) (by omega))
  have L₀ := V.bank (P:=P) (u:=D.queue) (by omega) C.left C.tags
  have R₀ := V.bank (P:=P) (u:=D.queue) (by omega) C.right C.tags
  obtain ⟨_,w,i,ps,_,_,parse,_,run,cost,post,flag,count,Q,_,_,_,_,next,
    pay,hl,hr'⟩ := hc.machine hr D.cur inp L₀ R₀ labels rows left right
  have W := V.saved (P:=P) (t:=w) (fun z hz => post z (.inl (by omega)))
  obtain ⟨bound,fst,snd⟩ := shape' hc hr D.cur inp parse
  have G : Band P b r n D.queue (4*(A.q.stream₀ ps).length) := ⟨by omega,bound⟩
  have K : Pins w r n D.queue (4*(A.q.stream₀ ps).length) :=
    ⟨(Parser.command_pins run 102 (by simp)).trans rows,
      (Parser.command_pins run 163 (by simp)).trans inp.base,by rw [←count,word_round],
      (Parser.command_pins run 178 (by simp)).trans left,(Parser.command_pins run 179 (by simp)).trans right⟩
  obtain ⟨t,T,moves,he,T₁,T₂,rep,sa,_,keep⟩ := W.play width sl K G Q
  have nextC := C.updated hc rep hl hr'
  have go : Exec (P.period probe) s (k+i+1+moves) t := by
    rw [Nat.add_assoc (k+i) 1 moves]
    exact .seq (.seq hk run) (.no flag he)
  obtain ⟨bill,_,_,len⟩ := rep.charge sl H.space.pos H.space.rank hη
  rw [←len] at bill
  obtain ⟨ticket,fresh⟩ := kept_stage H D mark inp fr post sa
  refine ⟨T,t,k+i+1,moves,go,go.run_compile text,?_,?_,?_,T₁,T₂,nextC,ticket,
    keep.2.trans flag,?_,?_,fresh⟩
  · unfold Delivery.read; omega
  · dsimp only [a,d];rw [fst,snd];exact rep
  · dsimp only [a];rw [fst];exact bill
  · rw [keep.1];exact next
  · rw [keep.1];exact pay

set_option maxHeartbeats 1500000 in
theorem periodMiss [Fintype E] (H : Present e B s hb g h) (width : P.Fits n b)
    (C : Aligned π σ τ B A)
    (hc : A.Restart A' cap es) (D : Delivery (n:=n) P probe s A)
    (text : (P.period probe).span < 2^b) (hη : 0 ≤ η) :
    ∃ t cpu, Exec (P.period probe) s cpu t ∧
      RAM.run (compile (P.period probe)) (cpu+1) (word b 0) s = some t ∧
      ((cpu+1:ℕ):ℝ) ≤ D.read + P.double r n + 2 ∧
      Present e B.clear t hb g h ∧ B.clear.Empty ∧ Aligned π σ τ B.clear A' ∧
      Ticket D t ∧ t.reg 170 = word b 1 ∧ t.reg 141 = word b 0 ∧ A'.q.Cursor (t.reg 141).val ∧
      Retained P s t r n D.first := by
  obtain ⟨v,k,hk,time,mark,inp,fr,_,_,_,_⟩ := D.stage H
  have high := (P.region 0 H.space).1
  have low := D.room
  have gap := D.bounds.1
  have V := H.saved (P:=P) (t:=v) (fun z hz => fr z (by omega) (by omega))
  obtain ⟨_,w,i,run,cost,post,flag,zero,next⟩ := hc.machine H.space.pos D.cur inp
  have W := V.saved (P:=P) (t:=w) (fun z hz => post z (.inl (by omega)))
  obtain ⟨t,j,hf,bill,T,z,mem,ctr⟩ := W.boundary width hη
  have nz : w.reg 170 ≠ word b 0 := by
    rw [flag]
    have := inp.width
    exact wNonzero (by omega) (by decide)
  have he : Exec (P.period probe) s (k+i+(1+j+1)) t := .seq (.seq hk run) (.yes nz hf)
  have stable : Saved P w t r n := by
    intro a ha
    apply mem
    rcases ha with ha|ha|ha
    · exact .inl (ha.trans_le ((Nat.le_add_right _ _).trans (H.space.low false)))
    · exact .inl ha.2
    · exact .inr ha
  obtain ⟨ticket,fresh⟩ := kept_stage H D mark inp fr post stable
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_,_,hl,hr',_⟩ := hc
  have C' : Aligned π σ τ B A' := ⟨by rw [hp];exact C.tags,
    by rw [hl];exact C.left,by rw [hr'];exact C.right⟩
  refine ⟨t,_,he,he.run_compile text,?_,T,z,C'.clear,ticket,
    (ctr 170 (by decide)).trans flag,(ctr 141 (by decide)).trans zero,?_,fresh⟩
  · have amount : ((k+i:ℕ):ℝ) ≤ D.read := by
      exact_mod_cast (show k+i≤D.read by unfold Delivery.read;omega)
    push_cast at amount bill ⊢
    linarith only [amount,bill]
  · rw [ctr 141 (by decide)];exact next

end WMI.PivotCache.Twin

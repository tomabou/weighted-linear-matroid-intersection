import WMI.PivotPatchSuccess
import WMI.CostReducedPeriod

/-! The native signed edit and winning reprioritization consume actual
Stage-level caps. The word envelope comes from the original input; the
layout width only controls the fixed compact tape addresses. -/
namespace WMI.PivotCache.Rebase.Resume.Generic
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin WMI.PivotCache.Twin.Journal
open WMI.GX.Net.Physical.Book.Link WMI.PivotCache.Rebase
open WMI.PivotCache.Rebase.Resume
set_option maxHeartbeats 2000000
noncomputable section
variable {E F : Type} [Field F] [DecidableEq F] [DecidableEq E] {b r n q g h cap M M' : ℕ}
  {s t : State b} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {es : List Event} {f : V E r→Bool}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd}

theorem raw (sp : Twin.Space q r n g h) (A : Edit.Aligned u.p u.q.labels)
    (labels : u.q.labels.length=n+r) (small : u.Small M) (fitSmall : 2*(M+1)<2^b)
    (safe : 2*(u.q.top+es.length+1)+1<2^b)
    (row : t.mem (word b 0)=word b r) (col : t.mem (word b 1)=word b n)
    (hdispatch : u.dispatch = some (cap,es)) (D : Delivery (n:=n) P probe s u)
    (K : Ticket D t) (lower : Lower s t r n)
    (I : Edit.Initial u s (keybase r n) f) :
    let live := answer (u.liveEntry D.lo).tape
    ∃ k v, Exec (code P.reserve) t k v ∧ k ≤ P.reserve+49+28*live.length ∧
      v.reg 226 = word b (u.q.top+es.length) ∧
      v.reg 141=t.reg 141 ∧ v.reg 170=t.reg 170 ∧
      Parser.Frame t v (keybase r n) (8*u.q.labels.length) ∧
      Edit.After u v (keybase r n) es (Edit.flag u f live) ∧
      Ticket D v ∧ v.reg 35=word b D.tape ∧ (v.reg 24).val=live.length ∧
      v.reg 140=word b (n+r) ∧ v.reg 230=word b (keybase r n) := by
  intro live
  have stop : Seed.limit r n≤P.stop r n := (Nat.le_add_right _ _).trans (P.arrays sp)
  have keys : keybase r n+8*(n+r+r)<Seed.limit r n := by
    have hr := sp.pos
    unfold keybase First.layout Seed.limit Seed.second Seed.first Slots.base
    dsimp;omega
  have large : 11<P.stop r n := by
    have hr := sp.pos
    unfold Seed.limit Seed.second Seed.first at stop
    omega
  have sep := (P.region 0 sp).1
  have gap := Kept.low K
  have high := Kept.high K
  have I' : Edit.Initial u t (keybase r n) f := by
    apply Emit.Old.keep I
    · rw [List.length_map,Physical.Book.Link.size,labels];omega
    · intro z _ l
      rw [List.length_map,Physical.Book.Link.size,labels] at l
      exact lower z (by omega)
  obtain ⟨z,go,mem,cursor,flag,address,len,tags,time,base⟩ := reload row col K
  have full : u.q.liveTop D.lo+live.length=u.q.top+es.length := by
    obtain ⟨_,_,eq⟩ := u.live_total sp.pos D.cur hdispatch
    change es = u.q.omissions D.lo ++ live at eq
    rw [eq,List.length_append,←Nat.add_assoc,u.q.liveTop_eq]
  have addressOK : keybase r n+8*(u.q.labels.length+r) < P.cell n := by rw [labels];omega
  have hl : P.cell n<2^b := by omega
  have job : Edit.Args u z D.tape (keybase r n) (u.q.liveTop D.lo) live := by
    refine ⟨?_,by omega,by omega,Or.inr (by omega),high.le,by omega,address,len,?_,time,base⟩
    · exact Journal.agree (Kept.tape K) high (fun i _ _ => congrFun mem i)
    · rw [labels]; exact tags
  have init : Edit.Initial u z (keybase r n) f :=
    Emit.Old.keep I' (by rw [List.length_map,Physical.Book.Link.size];omega) (fun i _ _ => congrFun mem i)
  obtain ⟨k,v,hk,paid,clk,post,after,save⟩ :=
    Edit.accepted sp.pos hdispatch D.cur A init small fitSmall job
  have out : Parser.Frame t v (keybase r n) (8*u.q.labels.length) :=
    fun x hx => (post x hx).trans (congrFun mem x)
  have lower (x : Word b) (lo : Seed.limit r n ≤ x.val) :
      v.mem x=t.mem x := out x (.inr (by rw [labels];omega))
  refine ⟨_,v,.seq go hk,by dsimp only [live];omega,clk,
    (save 141 (by decide) (by decide)).trans cursor,(save 170 (by decide) (by decide)).trans flag,
    out,after,?_,(save 35 (by decide) (by decide)).trans address,?_,
    (save 140 (by decide) (by decide)).trans tags,(save 230 (by decide) (by decide)).trans base⟩
  · exact Kept.frame K (fun z hz _ => lower z (by omega))
  · rw [save 24 (by decide) (by decide)];exact len

theorem patch (sp : Twin.Space q r n g h) (A : Edit.Aligned u.p u.q.labels)
    (labels : u.q.labels.length=n+r) (small : u.Small M) (fitSmall : 2*(M+1)<2^b)
    (newSmall : z.Small M') (newFit : 2*(M'+1)<2^b)
    (safe : 2*(u.q.top+es.length+1)+1<2^b)
    (row : t.mem (word b 0)=word b r) (col : t.mem (word b 1)=word b n)
    (hit : u.Commit z cap es) (D : Delivery (n:=n) P probe s u)
    (K : Ticket D t) (lower : Lower s t r n)
    (I : Edit.Initial u s (keybase r n) f) :
    let live := answer (u.liveEntry D.lo).tape
    ∃ k v, Exec (success P.reserve) t k v ∧ k ≤ P.reserve+67+53*live.length ∧
      Edit.Initial z v (keybase r n) (Edit.flag u f live) ∧
      v.reg 226=word b z.q.top ∧ v.reg 141=t.reg 141 ∧ v.reg 170=word b 0 ∧
      v.reg 140=word b (n+r) ∧ v.reg 230=word b (keybase r n) ∧
      Ticket D v ∧ Clean t v r n D.tape live.length := by
  intro live
  obtain ⟨k,o,go,pay,clk,cur,_,pr,after,ticket,loc,len,tags,base⟩ :=
    raw sp A labels small fitSmall safe row col hit.1 D K lower I
  have low : keybase r n+8*(n+r+r) ≤ Seed.limit r n := by
    unfold keybase First.layout Seed.limit Seed.second Seed.first Slots.base;dsimp;omega
  have stop : Seed.limit r n ≤ P.stop r n := (Nat.le_add_right _ _).trans (P.arrays sp)
  have sep := (P.region 0 sp).1
  have gap := Kept.low K
  have high := Kept.high K
  have exactWidth : P.cell n<2^b := by omega
  have count := labels
  have hw : 11<2^b := by have := sp.pos;omega
  have liveHigh : D.tape+3*live.length < 2^b := by
    obtain ⟨_,_,_,_,inp,_⟩ := D.run
    have L : D.tape+2*live.length ≤ D.queue := inp.low
    have H : D.queue+live.length < 2^b := inp.high
    omega
  obtain ⟨v,j,exec,cost,image,time,cursor,flag,labels,address,fr⟩ :=
    Promote.replay hit sp.pos D.cur A after newSmall newFit (by omega) hw (by rw [count];omega)
      clk base (by rw [count];exact tags) loc (Kept.tape ticket) len liveHigh
  have clean : Clean t v r n D.tape live.length := by
    intro x hx hp
    exact (fr x (by rw [count];omega) hp).trans (pr x (by rw [count];omega))
  refine ⟨_,v,.seq go exec,?_,image,time,cursor.trans cur,flag,labels.trans tags,
    address.trans base,?_,clean⟩
  · dsimp only [live];omega
  · exact Kept.frame K (fun x l hi => clean x (by omega) (.inl hi))


end
end WMI.PivotCache.Rebase.Resume.Generic

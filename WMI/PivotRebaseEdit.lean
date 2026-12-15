import WMI.PivotRebaseKeys
import WMI.PivotTwinTrial

/-!
# Price editing after a real numerical response

The numerical routine can overwrite all of the probe's work registers.
The three saved words in the journal suffice to resume the signed editor.
This code computes the old key address from the two problem dimensions;
there is no address, count or price supplied by a postprocessing oracle.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace WMI.GX
open WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n d i g h y : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}
  {u : Solver.Phase m} {f : V (Solver.Ground n r) r → Bool}
  {B : Twin.Book F r n}


open WMI.Search WMI.RAM WMI.Packed.Walk WMI.PivotCache.Twin.Journal

namespace Resume

def read : List Op :=
  [.mov 141 24,.mov 230 145,
   .alu .add 90 90 89,.load 226 90,.alu .add 90 90 89,.load 35 90,
   .alu .add 90 90 89,.load 24 90]

def enter (j : ℕ) :=
  Cmd.seq (.op (.mov 24 141)) (.seq (block SeedRAM.ColdStart.position)
    (.seq (block (Bank.position j)) (block read)))

variable {p top j : ℕ} {es : List Event}

theorem reload {r : ℕ} (row : s.mem (word b 0)=word b r)
    (col : s.mem (word b 1)=word b n) (K : Kept s (ptr j n) p top es) :
    ∃ t, Exec (enter j) s (j+39) t ∧ t.mem=s.mem ∧
      t.reg 141=s.reg 141 ∧ t.reg 170=s.reg 170 ∧ t.reg 35=word b p ∧
      (t.reg 24).val=es.length ∧ t.reg 140=word b (n+r) ∧
      t.reg 226=word b top ∧ t.reg 230=word b (keybase r n) := by
  let w := s.put 24 (s.reg 141)
  let z := execute SeedRAM.ColdStart.position w
  let v := execute (Bank.position j) z
  let t := execute read v
  have he : Exec (enter j) s (j+39) t := by
    have h := block_exec (Bank.position j) z
    have len : (Bank.position j).length=j+6 := by
      simp only [Bank.position,List.length_append,AspectGate.power_length,show Bank.move.length=4 from rfl,List.length_cons,List.length_nil]
      omega
    rw [len] at h
    rw [show j+39 = 1+(24+(j+6+8)) by omega]
    exact .seq .op (.seq (block_exec SeedRAM.ColdStart.position w) (.seq h (block_exec read v)))
  have arg : SeedRAM.Args z (SeedRAM.ColdStart.job r n) :=
    SeedRAM.ColdStart.place (show w.mem (word b 0)=word b r from row) col
  obtain ⟨⟨one,base⟩,me,reg⟩ := Bank.position_exec j (show Header z n from col)
  have mem : v.mem = s.mem := me
  have _top : Bin.eval .add (v.reg 90) (v.reg 89) = word b (ptr j n+1) := by
    change v.reg 90=word b _ at base
    change v.reg 89=word b 1 at one
    rw [base,one,wAdd]
  have snd : Bin.eval .add (word b (ptr j n+1)) (v.reg 89) = word b (ptr j n+2) := by
    change v.reg 89=word b 1 at one
    rw [one,wAdd]
  have trd : Bin.eval .add (word b (ptr j n+2)) (v.reg 89) = word b (ptr j n+3) := by
    change v.reg 89=word b 1 at one
    rw [one,wAdd]
  let x := Bin.eval .add (v.reg 90) (v.reg 89)
  let y := Bin.eval .add x (v.reg 89)
  refine ⟨t,he,mem,?_,?_,?_,?_,?_,?_,?_⟩
  · exact reg 24 (by decide) (by decide) (by decide) (by decide)
  · exact reg 170 (by decide) (by decide) (by decide) (by decide)
  · change v.mem y = _
    unfold y x
    rw [_top,snd,mem,K.loc]
  · change (v.mem (Bin.eval .add y (v.reg 89))).val = _
    unfold y x
    have := K.high
    rw [_top,snd,trd,mem,K.count,word_exact (by omega)]
  · exact (reg 140 (by decide) (by decide) (by decide) (by decide)).trans arg.limit
  · change v.mem x = _
    unfold x
    rw [_top,mem,K.clock]
  · exact (reg 145 (by decide) (by decide) (by decide) (by decide)).trans arg.keys

variable [DecidableEq F] {probe : Cmd} {cap lo : ℕ} {v : State b}

omit [DecidableEq F] in
private theorem band (P : Engines e η g h) (sp : Space q r n g h) :
    keybase r n + 8*(n+r+r) < Seed.limit r n ∧ Seed.limit r n ≤ P.stop r n ∧
    11 < P.stop r n ∧ 6 ≤ P.reserve := by
  have hr := sp.pos
  have hi := sp.right
  have stop : Seed.limit r n ≤ P.stop r n := (Nat.le_add_right _ _).trans (P.arrays sp)
  refine ⟨?_,stop,?_,?_⟩
  · unfold keybase First.layout Seed.limit Seed.second Seed.first Slots.base
    dsimp
    omega
  · unfold Seed.limit Seed.second Seed.first at stop;omega
  · unfold Engines.reserve Bank.next; omega

omit [DecidableEq F] in
theorem current (ha : a.admissible d) (P : Engines e η g h)
    (S : Stamp u) (K : Kept t (P.cell n) p top es) (lower : Lower s t r n)
    (I : Edit.Initial u s (keybase r n) f) : Edit.Initial u t (keybase r n) f := by
  have sp := P.space ha.1 ha.2.1
  obtain ⟨bound,stop,_⟩ := band P sp
  have line := (P.region 0 sp).1
  have := K.low
  have := K.high
  apply Emit.Old.keep I
  · rw [List.length_map,Physical.Book.Link.size,S.labels,Solver.length]; omega
  · intro z _ hi
    rw [List.length_map,Physical.Book.Link.size,S.labels,Solver.length] at hi
    exact lower _ (by omega)

def code (j : ℕ) := Cmd.seq (enter j) Edit.code

set_option maxHeartbeats 1200000 in
theorem raw (ha : a.admissible d) (R : Range r n d b) (step : Active m) 
    (A : Edit.Aligned u.p u.q.labels) (S : Stamp u)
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
  have I' := current ha P S K lower I
  obtain ⟨z,go,mem,cursor,flag,address,len,tags,time,base⟩ := reload row col K
  obtain ⟨keys,stop,large,expo⟩ := band P (P.space ha.1 ha.2.1)
  have sep := (P.region 0 (P.space ha.1 ha.2.1)).1
  have gap := Kept.low K
  have high := Kept.high K
  have labels : u.q.labels.length=n+r := by rw [S.labels,Solver.length]
  have fit : (n+2)^P.reserve < 2^b := by
    change P.cell n<2^b
    omega
  have safe := (Stage.native_priority ha.1 ha.2.1 le_rfl expo fit S.clock hdispatch).1
  have full : u.q.liveTop D.lo+live.length=u.q.top+es.length := by
    obtain ⟨_,_,eq⟩ := u.live_total ha.1 D.cur hdispatch
    change es = u.q.omissions D.lo ++ live at eq
    rw [eq,List.length_append,←Nat.add_assoc,u.q.liveTop_eq]
  have addressOK : keybase r n+8*(u.q.labels.length+r) < P.cell n := by rw [labels];omega
  have hl : P.cell n<2^b := fit
  have job : Edit.Args u z D.tape (keybase r n) (u.q.liveTop D.lo) live := by
    refine ⟨?_,by omega,by omega,Or.inr (by omega),high.le,by omega,address,len,?_,time,base⟩
    · exact Journal.agree (Kept.tape K) high (fun i _ _ => congrFun mem i)
    · rw [labels]; exact tags
  have init : Edit.Initial u z (keybase r n) f :=
    Emit.Old.keep I' (by rw [List.length_map,Physical.Book.Link.size];omega) (fun i _ _ => congrFun mem i)
  obtain ⟨width,small,_⟩ := S.visits ha.1 R step
  obtain ⟨k,v,hk,paid,clk,post,after,save⟩ :=
    Edit.accepted ha.1 hdispatch D.cur A init small (by omega) job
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

theorem edit {B' : Twin.Book F r n} (ha : a.admissible d) (R : Range r n d b) (step : Active m) 
    (A : Official B u) (S : Stamp u) (H : Present e B' t hb g h)
    (hdispatch : u.dispatch = some (cap,es)) (D : Delivery (n:=n) P probe s u)
    (K : Ticket D t) (fr : Retained P s t r n D.first)
    (I : Edit.Initial u s (keybase r n) f) :
    let live := answer (u.liveEntry D.lo).tape
    ∃ k v, Exec (code P.reserve) t k v ∧ k ≤ P.reserve+49+28*live.length ∧
      v.reg 226 = word b (u.q.top+es.length) ∧
      v.reg 141=t.reg 141 ∧ v.reg 170=t.reg 170 ∧
      Parser.Frame t v (keybase r n) (8*u.q.labels.length) ∧
      Edit.After u v (keybase r n) es (Edit.flag u f live) ∧
      Twin.Loop.Protected P t v r n ∧ Present e B' v hb g h ∧ Ticket D v := by
  intro live
  obtain ⟨k,v,go,clock,counter,cur,flag,out,after,K',_⟩ :=
    raw ha R step (official ha A S) S H.rows H.cols hdispatch D K fr.1 I
  obtain ⟨keys,stop,large,_⟩ := band P H.space
  have sep := (P.region 0 H.space).1
  have gap := Kept.low K
  have high := Kept.high K
  have labels : u.q.labels.length=n+r := by rw [S.labels,Solver.length]
  have hl : P.cell n<2^b := by omega
  have lower (x : Word b) (lo : Seed.limit r n ≤ x.val) :
      v.mem x=t.mem x := out x (.inr (by rw [labels];omega))
  have pr : Twin.Loop.Protected P t v r n := by
    have pk : 1<keybase r n := by have := ha.1;unfold keybase First.layout;dsimp;omega
    refine ⟨⟨out _ (.inl ?_),out _ (.inl ?_)⟩,fun x hx _ => lower _ hx,?_,?_⟩
    · rw [word_exact (by omega)];omega
    · rw [word_exact (by omega)];omega
    · intro x y lo _
      exact lower y (((Nat.le_add_right _ _).trans (H.space.low x)).trans lo)
    · exact lower _ (by rw [word_exact hl];omega)
  exact ⟨k,v,go,clock,counter,cur,flag,out,after,pr,H.frame pr.hdr pr.tags pr.banks,K'⟩

end Resume
end WMI.PivotCache.Rebase

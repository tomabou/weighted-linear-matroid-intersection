import WMI.SearchEmitLeaf

/-!
# A single interaction with the support engine

The loop guard is (pending seeds + stack depth) times the stop latch.
This file bounds a transition by a constant plus the actual callback
charge and includes the work of preparing the request and emitting
the events. For each transition at least one event is emitted.
-/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM
variable {b p z d k room : ℕ} {f : Frozen} {v w : Node} {m : Marks} {s t : State b}
variable {ss : List Seed} {vs : Seen} {es : List Event} {E : Engine b f}

def guard (s : State b) (ss : List Seed) (vs : Seen) : Prop :=
  s.reg 18 = word b 1 ∧ s.reg 20 = word b (ss.length+vs.length)

theorem guard.test (g : guard s ss vs) (h : Ready E s p z d ss vs es m k)
    (ne : 0 < ss.length+vs.length) : s.reg 20 ≠ word b 0 := by
  have h₀ := h.data.mid;have h₁ := h.data.cap;have h₂ := h.data.high
  rw [g.2];exact nz ne (by omega)

def AfterTest (t : State b) (ss : List Seed) (vs : Seen) (stop : Bool) : Prop :=
  if stop then t.reg 20 = word b 0 else guard t ss vs

theorem Ready.tick {stop : Bool} (h : Ready E s p z d ss vs es m k)
    (on : s.reg 18 = word b (if stop then 0 else 1)) :
    let t := execute test s
    Ready E t p z d ss vs es m k ∧ Keep E s t ∧ AfterTest t ss vs stop := by
  intro t
  have r := h.reg
  refine ⟨⟨h.data.upper (fun _ _ => rfl),
    ⟨r.ptr,r.roots,r.cursor,r.depth,r.dst,r.count,r.one,r.two⟩,h.hold⟩,⟨?_,fun _ _ => rfl⟩,?_⟩
  · intro i hi
    apply PivotCache.Move.Preserves.value (block_exec test s)
    simp only [test,block,PivotCache.Move.Preserves]
    repeat' first | constructor | exact later i hi _ (by decide)
  · have state : t.reg 20 = word b ((ss.length+vs.length)*(if stop then 0 else 1)) := by
      change Bin.eval .mul (Bin.eval .add (s.reg 11) (s.reg 13)) (s.reg 18) = _
      rw [r.roots,r.depth,Parser.add,on]
      apply Fin.ext
      simp only [Bin.eval,word_val,← Nat.mul_mod]
    cases stop
    · exact ⟨on,by simpa using state⟩
    · exact by simpa [AfterTest] using state

def Transition (E : Engine b f) (s : State b) (k p z d : ℕ)
    (ss : List Seed) (vs : Seen) (es : List Event) (m : Marks) (stop : Bool) (cost : ℕ) :=
  ∃ t clocks k', Exec (body E.code) s clocks t ∧ clocks+k'+2 ≤ k+cost ∧
    Ready E t p z d ss vs es m k' ∧ Protected E s t ∧ AfterTest t ss vs stop

theorem Ready.rootSkip {a : Seed} {g : ℕ} (h : Ready E s p z d (a::ss) [] es m k)
    (live : s.reg 18 = word b 1) (root : forget a.2 = .source false g)
    (old : f.Was m (.source false g)) (ok : E.ok (.source false g))
    (high : d+2*(es.length+1) < 2^b) :
    Transition E s k (p+3) z d ss [] (es++[.marker a.1]) m false
      (E.fees.cost [.marker a.1]) := by
  obtain ⟨t,he,ht,fr,port,on⟩ := h.root root high
  obtain ⟨u,n,k',hq,charge,ready,safe,rep,_,again⟩ := ht.call port ok trivial
  rw [lookup,ite_eq_left old] at rep ready charge
  have skip : Exec reply u 2 u := .no rep (.no ready.reg.depth .skip)
  obtain ⟨out,stable,flag⟩ := ready.tick (stop:=false) (again.trans (on.trans live))
  refine ⟨_,_,_,.seq he (.seq hq (.seq skip (block_exec _ _))),?_,out,
    (fr.protect.trans safe).trans stable.protect,flag⟩
  simp only [Fees.extra] at charge
  simp [Fees.cost,Fees.toll,test]
  omega

theorem Ready.rootEnter {a : Seed} {g : ℕ} (h : Ready E s p z d (a::ss) [] es m k)
    (live : s.reg 18 = word b 1) (root : forget a.2 = .source false g)
    (new : ¬ f.Was m (.source false g)) (ok : E.ok (.source false g))
    (hw : 11 < 2^b) (high : d+2*(es.length+2) < 2^b) (space : z+2 ≤ d) :
    Transition E s k (p+3) z d ss [.source false g] (es++[.marker a.1,.enter false g])
      (f.mark m (.source false g)) false (E.fees.cost [.marker a.1,.enter false g]) := by
  obtain ⟨t,he,ht,fr,port,on⟩ := h.root root (by omega)
  obtain ⟨u,n,k',hq,charge,ready,safe,rep,_,again⟩ := ht.call port ok trivial
  rw [lookup,ite_eq_right new] at rep ready charge
  have hx : (opening f.mate (.source false g)).length = 1 := rfl
  obtain ⟨w,y,run,hy,done,kept,flag⟩ := ready.hit rep (again.trans (on.trans live)) hw
    (by rw [hx,List.length_append,List.length_singleton];omega) space
  obtain ⟨out,stable,rest⟩ := done.tick flag
  rw [List.append_assoc] at out
  refine ⟨_,_,_,.seq he (.seq hq (.seq run (block_exec _ _))),?_,out,
    ((fr.protect.trans safe).trans kept.protect).trans stable.protect,rest⟩
  simp only [Fees.extra] at charge
  simp [Fees.cost,Fees.toll,test]
  omega

theorem Ready.pop (h : Ready E s p z d ss (v::vs) es m k)
    (live : s.reg 18 = word b 1) (miss : f.nextChild m v = none) (ok : E.ok v) (old : f.Was m v)
    (high : d+2*(es.length+1) < 2^b) :
    Transition E s k p z d ss vs (es++[.ret v]) m false (E.fees.cost [.ret v]) := by
  obtain ⟨t,he,ht,fr,port,on⟩ := h.peek
  obtain ⟨u,n,k',hq,charge,ready,safe,rep,query,again⟩ := ht.call port ok old
  rw [lookup,miss] at rep ready charge
  obtain ⟨w,run,done,kept,flag⟩ := ready.miss query rep high
  obtain ⟨out,stable,rest⟩ := done.tick (stop:=false) (flag.trans (again.trans (on.trans live)))
  refine ⟨_,_,_,.seq he (.seq hq (.seq run (block_exec _ _))),?_,out,
    ((fr.protect.trans safe).trans kept.protect).trans stable.protect,rest⟩
  simp only [Fees.extra] at charge
  simp [Fees.cost,Fees.toll,test]
  omega

theorem Ready.pushChild (h : Ready E s p z d ss (v::vs) es m k)
    (live : s.reg 18 = word b 1) (hit : f.nextChild m v = some w) (ok : E.ok v) (old : f.Was m v)
    (hw : 11 < 2^b) (high : d+2*(es.length+(opening f.mate w).length) < 2^b)
    (space : z+2*((v::vs).length+1) ≤ d) :
    Transition E s k p z d ss (w::v::vs) (es++opening f.mate w)
      (f.mark m w) (halt f w) (E.fees.cost (opening f.mate w)) := by
  obtain ⟨t,he,ht,fr,port,on⟩ := h.peek
  obtain ⟨u,n,k',hq,charge,ready,safe,rep,_,again⟩ := ht.call port ok old
  rw [lookup,hit] at rep ready charge
  obtain ⟨w',y,run,hy,done,kept,flag⟩ := ready.hit rep (again.trans (on.trans live)) hw high space
  obtain ⟨out,stable,rest⟩ := done.tick flag
  refine ⟨_,_,_,.seq he (.seq hq (.seq run (block_exec _ _))),?_,out,
    ((fr.protect.trans safe).trans kept.protect).trans stable.protect,rest⟩
  have len := open_pos f w
  have le : 50+E.fees.unit ≤ (50+E.fees.unit)*(opening f.mate w).length :=
    Nat.le_mul_of_pos_right _ len
  have money : E.fees.extra (some w) ≤ ((opening f.mate w).map E.fees.toll).sum := by
    rcases w with ⟨_|_,_⟩|⟨_,_⟩ <;> simp [opening,Fees.extra,Fees.toll]
  unfold Fees.cost
  rw [show test.length = 2 from rfl]
  omega

end WMI.Search.Emit


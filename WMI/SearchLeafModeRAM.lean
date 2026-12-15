import WMI.SearchLeafCursor
import WMI.SearchAtomHigh

/-! # Native mode words for a predecessor-selected leaf
An ordinary compare/branch chooses leaf, pair or delayed mate; source
atoms always take the source template. The plain and crossing tags at
this same endpoint are physically written in pairs. -/
namespace WMI.Search.LeafCursor.ModeRAM
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Search.Atom
variable {b cut rank other m p : ℕ} {s t : State b} {i mate : Bool}

def target (i mate : Bool) (cut other : ℕ) : Mode :=
  if mate then if cut≤other then .pair i else .delay i else .leaf i

def choose : List Op :=
  [.lit 107 4,.alu .add 107 107 102,.lit 108 6,.alu .add 108 108 102,
   .alu .lt 109 104 55]
def owned : List Op := [.lit 108 10,.alu .add 108 108 102]
def delayed : List Op := [.lit 108 8,.alu .add 108 108 102]
def choice : Cmd := .seq (block choose) (.branch 101
  (.seq (block owned) (.branch 109 (block delayed) .skip)) .skip)

structure Args (s : State b) (i mate : Bool) (cut rank other m p : ℕ) : Prop where
  mateBit : s.reg 101=word b mate.toNat
  side : s.reg 102=word b i.toNat
  here : s.reg 103=word b rank
  there : s.reg 104=word b other
  current : s.reg 55=word b cut
  modeBase : s.reg 105=word b m
  rankBase : s.reg 106=word b p

structure Ready (s : State b) (i : Bool) (ms mt : Mode) (rank m p : ℕ) : Prop where
  src : s.reg 107=word b ms.number
  tgt : s.reg 108=word b mt.number
  here : s.reg 103=word b rank
  modeBase : s.reg 105=word b m
  rankBase : s.reg 106=word b p
  side : s.reg 102=word b i.toNat

theorem classify (A : Args s i mate cut rank other m p)
    (hc : cut<2^b) (ho : other<2^b) (hb : 1<2^b) :
    ∃ t k, Exec choice s k t ∧ k≤14 ∧
      Ready t i (.src i) (target i mate cut other) rank m p ∧ t.mem=s.mem := by
  let u := execute choose s
  have hsrc : u.reg 107=word b (Mode.src i).number := by
    change Bin.eval .add (word b 4) (s.reg 102)=_
    rw [A.side,wAdd]
    rfl
  have hcmp : u.reg 109=word b (if other<cut then 1 else 0) := by
    change Bin.eval .lt (s.reg 104) (s.reg 55)=_
    rw [A.there,A.current,Bin.eval,word_exact hc,word_exact ho]
  cases mate with
  | false =>
    have z : u.reg 101=word b 0 := A.mateBit
    have leaf : u.reg 108=word b (Mode.leaf i).number := by
      change Bin.eval .add (word b 6) (s.reg 102)=_
      rw [A.side,wAdd]
      rfl
    exact ⟨u,6,.seq (block_exec _ _) (.no z .skip),by decide,
      ⟨hsrc,leaf,A.here,A.modeBase,A.rankBase,A.side⟩,rfl⟩
  | true =>
    have z : u.reg 101≠word b 0 := A.mateBit ▸ wNonzero hb (by decide)
    let v := execute owned u
    by_cases wait : other<cut
    · have c : v.reg 109≠word b 0 := by
        change u.reg 109≠word b 0
        rw [hcmp,ite_eq_left wait]
        exact wNonzero hb (by decide)
      let w := execute delayed v
      have val : w.reg 108=word b (target i true cut other).number := by
        change Bin.eval .add (word b 8) (s.reg 102)=_
        rw [A.side,wAdd,target,ite_eq_left rfl,ite_eq_right (not_le_of_gt wait)]
        rfl
      exact ⟨w,13,.seq (block_exec _ _) (.yes z (.seq (block_exec _ _)
        (.yes c (block_exec _ _)))),by decide,⟨hsrc,val,A.here,A.modeBase,A.rankBase,A.side⟩,rfl⟩
    · have c : v.reg 109=word b 0 := by
        change u.reg 109=word b 0
        rw [hcmp,ite_eq_right wait]
      have val : v.reg 108=word b (target i true cut other).number := by
        change Bin.eval .add (word b 10) (s.reg 102)=_
        rw [A.side,wAdd,target,ite_eq_left rfl,ite_eq_left (le_of_not_gt wait)]
        rfl
      exact ⟨v,10,.seq (block_exec _ _) (.yes z (.seq (block_exec _ _) (.no c .skip))),
        by decide,⟨hsrc,val,A.here,A.modeBase,A.rankBase,A.side⟩,rfl⟩

def emit (breg vreg : Reg) (o : ℕ) : List Op :=
  [.lit 111 o,.alu .add 111 111 102,.alu .add 111 breg 111,.store 111 vreg,
   .lit 112 12,.alu .add 111 111 112,.store 111 vreg]

def dump : List Op :=
  emit 105 107 15 ++ emit 105 108 17 ++ [.lit 110 1,.alu .add 110 103 110] ++
    emit 106 110 15 ++ emit 106 103 17

def command : Cmd := .seq choice (block dump)

def Out (s : State b) (i : Bool) (m p rank : ℕ) (mt : Mode) : Prop :=
  (s.mem (word b (m+15+i.toNat))=word b (Mode.src i).number ∧
    s.mem (word b (m+27+i.toNat))=word b (Mode.src i).number) ∧
  (s.mem (word b (m+17+i.toNat))=word b mt.number ∧
    s.mem (word b (m+29+i.toNat))=word b mt.number) ∧
  (s.mem (word b (p+15+i.toNat))=word b (rank+1) ∧
    s.mem (word b (p+27+i.toNat))=word b (rank+1)) ∧
  (s.mem (word b (p+17+i.toNat))=word b rank ∧
    s.mem (word b (p+29+i.toNat))=word b rank)

def Frame (s t : State b) (i : Bool) (m p : ℕ) : Prop :=
  ∀ a : Word b, (∀ o:ℕ, o=15 ∨ o=17 ∨ o=27 ∨ o=29 →
    a.val≠m+o+i.toNat ∧ a.val≠p+o+i.toNat) → t.mem a=s.mem a

private theorem emit_mem {base value o : ℕ} {br vr : Reg}
    (ha : br≠111) (hb : vr≠111) (hc : vr≠112)
    (A : s.reg br=word b base) (V : s.reg vr=word b value)
    (S : s.reg 102=word b i.toNat) :
    (execute (emit br vr o) s).mem=
      ((s.write (word b (base+o+i.toNat)) (word b value)).write
        (word b (base+(o+12)+i.toNat)) (word b value)).mem := by
  unfold emit
  simp only [execute_cons,execute_nil,Op.exec,State.put_eq,State.write_reg,
    State.put_ne (i:=102) (d:=111) _ _ (by decide),State.put_ne _ _ ha,
    State.put_ne _ _ hb,State.put_ne _ _ hc,
    State.put_ne (i:=111) (d:=112) _ _ (by decide),A,V,S,wAdd]
  rw [show base+(o+i.toNat)+12=base+(o+12)+i.toNat by omega,
    show base+(o+i.toNat)=base+o+i.toNat by omega]
  rfl

theorem dump_mem (O : Ready s i (.src i) (target i mate cut other) rank m p) :
    let w := execute dump s
    w.mem =
      ((((((((s.write (word b (m+15+i.toNat)) (word b (Mode.src i).number)).write
        (word b (m+27+i.toNat)) (word b (Mode.src i).number)).write
        (word b (m+17+i.toNat)) (word b (target i mate cut other).number)).write
        (word b (m+29+i.toNat)) (word b (target i mate cut other).number)).write
        (word b (p+15+i.toNat)) (word b (rank+1))).write
        (word b (p+27+i.toNat)) (word b (rank+1))).write
        (word b (p+17+i.toNat)) (word b rank)).write
        (word b (p+29+i.toNat)) (word b rank)).mem := by
  intro w
  have f0 := emit_mem (o:=15) (by decide) (by decide) (by decide) O.modeBase O.src O.side
  let s₁ := execute (emit 105 107 15) s
  have f1 := emit_mem (s:=s₁) (br:=105) (vr:=108) (o:=17) (by decide) (by decide) (by decide) O.modeBase O.tgt O.side
  let s₂ := execute (emit 105 108 17) s₁
  let s₃ := execute [.lit 110 1,.alu .add 110 103 110] s₂
  have sr : s₃.reg 110=word b (rank+1) := by
    change Bin.eval .add (s.reg 103) (word b 1)=_
    rw [O.here,wAdd]
  have f2 := emit_mem (s:=s₃) (br:=106) (vr:=110) (o:=15) (by decide) (by decide) (by decide) O.rankBase sr O.side
  let s₄ := execute (emit 106 110 15) s₃
  have f3 := emit_mem (s:=s₄) (br:=106) (vr:=103) (o:=17) (by decide) (by decide) (by decide) O.rankBase O.here O.side
  have fs1 : s₁.mem=_ := f0
  have fs2 : s₂.mem=_ := f1
  have fs3 : s₃.mem=s₂.mem := rfl
  have fs4 : s₄.mem=_ := f2
  change (execute (emit 106 103 17) s₄).mem=_
  rw [f3]
  funext z
  simp only [State.write]
  rw [congrFun fs4 z]
  simp only [State.write]
  rw [congrFun fs3 z,congrFun fs2 z]
  simp only [State.write]
  rw [congrFun fs1 z]
  rfl

set_option maxHeartbeats 950000 in
theorem emit_all (A : Args s i mate cut rank other m p)
    (hc : cut<2^b) (ho : other<2^b) (hb : 1<2^b)
    (hm : m+32≤2^b) (hp : p+32≤2^b) (sep : m+32≤p ∨ p+32≤m) :
    ∃ t k, Exec command s k t ∧ k≤44 ∧ Out t i m p rank (target i mate cut other) ∧
      Frame s t i m p := by
  obtain ⟨u,k,ec,hk,MO,mu⟩ := classify A hc ho hb
  let v := execute dump u
  have dumpRun : Exec (block dump) u 30 v := block_exec _ _
  have rwMem : v.mem=_ := dump_mem MO
  have sideSmall : i.toNat≤1 := by cases i <;> decide
  have exactM (o : ℕ) (h : o=15 ∨ o=17 ∨ o=27 ∨ o=29) :
      (word b (m+o+i.toNat)).val=m+o+i.toNat := word_exact (by omega)
  have exactP (o : ℕ) (h : o=15 ∨ o=17 ∨ o=27 ∨ o=29) :
      (word b (p+o+i.toNat)).val=p+o+i.toNat := word_exact (by omega)
  refine ⟨v,k+30,.seq ec dumpRun,by omega,?_,?_⟩
  · unfold Out
    rw [rwMem]
    simp only [State.write,Fin.ext_iff,exactM 15 (by decide),exactM 17 (by decide),exactM 27 (by decide),
      exactM 29 (by decide),exactP 15 (by decide),exactP 17 (by decide),exactP 27 (by decide),exactP 29 (by decide)]
    repeat' constructor
    all_goals
      repeat' first | rfl | split
      all_goals omega
  · intro a outside
    have neM (o : ℕ) (h : o=15 ∨ o=17 ∨ o=27 ∨ o=29) : a≠word b (m+o+i.toNat) := by
      simp only [ne_eq,Fin.ext_iff,exactM o h]
      exact (outside o h).1
    have neP (o : ℕ) (h : o=15 ∨ o=17 ∨ o=27 ∨ o=29) : a≠word b (p+o+i.toNat) := by
      simp only [ne_eq,Fin.ext_iff,exactP o h]
      exact (outside o h).2
    rw [rwMem]
    simp only [State.write_ne _ _ (neM 15 (by decide)),State.write_ne _ _ (neM 17 (by decide)),
      State.write_ne _ _ (neM 27 (by decide)),State.write_ne _ _ (neM 29 (by decide)),
      State.write_ne _ _ (neP 15 (by decide)),State.write_ne _ _ (neP 17 (by decide)),
      State.write_ne _ _ (neP 27 (by decide)),State.write_ne _ _ (neP 29 (by decide)),mu]

theorem saves (j : Reg) (h : j.val<107 ∨ 112<j.val) : Rows.saves j command=true := by
  have ne (x : Reg) (hx : 107≤x.val ∧ x.val≤112) : j≠x := by intro e;subst x;omega
  simp [command,choice,choose,owned,delayed,dump,emit,block,Rows.saves,Rows.silent,
    ne 107 (by decide),ne 108 (by decide),ne 109 (by decide),ne 110 (by decide),ne 111 (by decide),
    ne 112 (by decide)]

end WMI.Search.LeafCursor.ModeRAM

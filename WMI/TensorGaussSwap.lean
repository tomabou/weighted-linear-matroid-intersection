import WMI.PackedWalk

/-! Native scalar augmented-row exchange. The two physical row addresses
and common physical width are runtime words. Equal addresses cause no
loads or stores; unequal rows swap the raw words of both halves. -/
namespace WMI.TensorPrune.GaussSwap
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b a c n : ℕ} {s t : State b}

def test : Op := .alu .eq 150 151 152
def start : List Op := [.mov 154 151,.mov 155 152,.mov 156 153,.lit 159 1]

def body : List Op :=
  [.load 157 154,.load 158 155,.store 154 158,.store 155 157,
    .alu .add 154 154 159,.alu .add 155 155 159,.alu .sub 156 156 159]

def loop : Cmd := .loop 156 (block body)
def code : Cmd := .seq (.op test) (.branch 150 .skip (.seq (block start) loop))

def ticks (a c n : ℕ) := if a=c then 3 else 7+9*n

structure Args (s : State b) (a c n : ℕ) : Prop where
  aPtr : s.reg 151 = word b a
  cPtr : s.reg 152 = word b c
  size : s.reg 153 = word b n

structure Room (b a c n : ℕ) : Prop where
  aStart : a < 2^b
  cStart : c < 2^b
  aFit : a+n ≤ 2^b
  cFit : c+n ≤ 2^b
  width : n < 2^b
  one : 1 < 2^b
  sep : a=c ∨ a+n≤c ∨ c+n≤a

structure Cursor (s : State b) (a c n : ℕ) : Prop where
  aPtr : s.reg 154 = word b a
  cPtr : s.reg 155 = word b c
  left : s.reg 156 = word b n
  one : s.reg 159 = word b 1

def Outside (s t : State b) (a c n : ℕ) : Prop :=
  ∀ z : Word b, (z.val<a ∨ a+n≤z.val) → (z.val<c ∨ c+n≤z.val) → t.mem z=s.mem z

def View (s t : State b) (a c n : ℕ) : Prop :=
  ∀ i<n, t.mem (word b (a+i))=s.mem (word b (c+i)) ∧
    t.mem (word b (c+i))=s.mem (word b (a+i))

theorem loop_exec (A : Cursor s a c n) (af : a+n ≤ 2^b) (cf : c+n ≤ 2^b)
    (nfit : n < 2^b) (sep : a+n≤c ∨ c+n≤a) :
    ∃ t, Exec loop s (1+9*n) t ∧ Outside s t a c n ∧ View s t a c n := by
  induction n generalizing s a c with
  | zero =>
    exact ⟨s,.stop A.left,fun _ _ _=>rfl,fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    let u := execute body s
    have fm : u.mem = ((s.write (word b a) (s.mem (word b c))).write
        (word b c) (s.mem (word b a))).mem := by
      change ((s.write (s.reg 154) (s.mem (s.reg 155))).write
        (s.reg 155) (s.mem (s.reg 154))).mem = _
      rw [A.aPtr,A.cPtr]
    have A' : Cursor u (a+1) (c+1) n := by
      refine ⟨?_,?_,?_,A.one⟩
      · change Bin.eval .add (s.reg 154) (s.reg 159) = _
        rw [A.aPtr,A.one,wAdd]
      · change Bin.eval .add (s.reg 155) (s.reg 159) = _
        rw [A.cPtr,A.one,wAdd]
      · change Bin.eval .sub (s.reg 156) (s.reg 159) = _
        rw [A.left,A.one,wSub nfit (by omega)]
        rfl
    have Aexact := word_exact (b:=b) (show a < 2^b by omega)
    have Cexact := word_exact (b:=b) (show c < 2^b by omega)
    have disj : word b a ≠ word b c := by
      intro e
      have h := congrArg Fin.val e
      rw [Aexact,Cexact] at h
      omega
    have hw : Outside s u a c 1 := by
      intro z ha hc
      rw [fm,State.write_ne,State.write_ne]
      · intro e; rw [e,Aexact] at ha;omega
      · intro e; rw [e,Cexact] at hc;omega
    obtain ⟨t,rt,fr,V⟩ := ih A' (by omega) (by omega) (by omega) (by omega)
    refine ⟨t,?_,?_,?_⟩
    · rw [show 1+9*(n+1)=1+body.length+1+(1+9*n) by simp [body];omega]
      exact .more (A.left ▸ wNonzero nfit (by omega)) (block_exec _ _) rt
    · intro z ha hc
      exact (fr z (by omega) (by omega)).trans (hw z (by omega) (by omega))
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        have keepA : a < c+1 ∨ c+1+n ≤ a := by omega
        have keepC : c < a+1 ∨ a+1+n ≤ c := by omega
        refine ⟨?_,?_⟩
        · rw [fr _ (by rw [Aexact];omega) (by rw [Aexact];exact keepA),fm,State.write_ne _ _ disj,
            State.write_eq]
        · rw [fr _ (by rw [Cexact];exact keepC) (by rw [Cexact];omega),fm,State.write_eq]
      | succ i =>
        have add1 (x : ℕ) : x+(i+1)=x+1+i := by omega
        obtain ⟨ha,hc⟩ := V i (by omega)
        rw [← add1 a,← add1 c] at ha hc
        refine ⟨ha.trans (hw _ ?_ ?_),hc.trans (hw _ ?_ ?_)⟩
        all_goals rw [word_exact (by omega)]
        all_goals omega

theorem exec (A : Args s a c n) (R : Room b a c n) :
    ∃ t, Exec code s (ticks a c n) t ∧ Outside s t a c n ∧ View s t a c n := by
  let u := test.exec s
  have h : u.reg 150 = word b (if a=c then 1 else 0) := by
    change Bin.eval .eq (s.reg 151) (s.reg 152) = _
    rw [A.aPtr,A.cPtr,Bin.eval,word_exact R.aStart,word_exact R.cStart]
  by_cases eq : a=c
  · have f : u.reg 150 ≠ word b 0 := by rw [h,ite_eq_left eq];exact wNonzero R.one (by decide)
    refine ⟨u,?_,fun _ _ _=>rfl,?_⟩
    · rw [ticks,ite_eq_left eq]
      exact .seq .op (.yes f .skip)
    · subst c
      exact fun _ _ => ⟨rfl,rfl⟩
  · have f : u.reg 150 = word b 0 := by rw [h,ite_eq_right eq]
    let v := execute start u
    have B : Cursor v a c n := ⟨A.aPtr,A.cPtr,A.size,rfl⟩
    have sep : a+n≤c ∨ c+n≤a := R.sep.resolve_left eq
    obtain ⟨t,run,fr,view⟩ := loop_exec B R.aFit R.cFit R.width sep
    refine ⟨t,?_,fr,view⟩
    · rw [ticks,ite_eq_right eq,show 7+9*n=1+(1+(4+(1+9*n))) by omega]
      exact .seq .op (.no f (.seq (block_exec _ _) run))

theorem saves (z : Reg) (hz : z.val<150 ∨ 150<z.val∧z.val<154 ∨ 159<z.val) :
    Rows.saves z code = true := by
  have ne (i : Reg) (h : i.val=150 ∨ (154≤i.val∧i.val≤159)) : z ≠ i := by intro eq; subst i;omega
  simp [code,test,start,loop,body,block,Rows.saves,Rows.silent,ne 150 (by decide),
    ne 154 (by decide),ne 155 (by decide),ne 156 (by decide),
    ne 157 (by decide),ne 158 (by decide),ne 159 (by decide)]

theorem compiled (A : Args s a c n) (R : Room b a c n) (fit : code.span < 2^b) :
    ∃ t, RAM.run (compile code) (ticks a c n+1) (word b 0) s=some t ∧
      Outside s t a c n ∧ View s t a c n ∧
      (∀ z : Reg, z.val<150 ∨ 150<z.val∧z.val<154 ∨ 159<z.val → t.reg z=s.reg z) := by
  obtain ⟨t,run,frame,view⟩ := exec A R
  exact ⟨t,run.run_compile fit,frame,view,fun z h=>Rows.saved run z (saves z h)⟩

end WMI.TensorPrune.GaussSwap

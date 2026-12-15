import WMI.SearchNestedPlan

/-!
# One fixed epoch command from live seeds through arbitrary-depth cuts

The program reads the two endpoint addresses from the trailer of the
static schedule. r24 is the actual record count, r27 the actual
acceptance bit. On acceptance r162 and r164 already address the parser.
-/
namespace WMI.Search.Nested.Dispatch
open WMI.RAM WMI.Search.Cut WMI.Search.Splice WMI.Search.Cross WMI.Search.RouteRAM
variable {f : Frozen} {top : ℕ} {xs : List Token} {ys zs : List Packet} {caps : Budget}
variable {b i j k l p q d a e c h n m pc : ℕ} {s t u : State b} {load : Cmd}

variable {shield : Reg → Prop} {x : Line} {ls rs : List Line} {P Q : State b → Prop}

variable {w y z : ℕ} {origin : State b}

variable {α : Type} {M : Bus b α} {T : Plan α} {ss : List Seed}

def beginLoop : List Op := [.mov 24 5,.lit 88 1]
def trailer : List Op := [.load 34 87,.alu .add 87 87 88,.load 35 87]
def parser : List Op := [.mov 162 35,.mov 164 24]
def code (load : Cmd) := Cmd.seq Nested.boot (.seq (block beginLoop)
  (.seq (loop load) (.seq (block trailer) (.seq strip (block parser)))))

def deliver (t : State b) (d : ℕ) (out : Option (List Event)) :=
  Atom.Concludes t d out ∧ t.reg 162=word b d ∧ t.reg 164=t.reg 24

theorem strip_ports (ex : Exec strip s k t) (i : Reg) (hi : 87 ≤ i.val) :
    t.reg i=s.reg i := by
  cases ex with
  | seq first last =>
    cases last with
    | seq go last =>
      have ne (j : Reg) (h : j.val<87) : i ≠ j := by rintro rfl;omega
      refine (PivotCache.Move.Preserves.value last (ne _ (by decide))).trans
        ((splice_ports go i (.inr hi)).trans ?_)
      exact PivotCache.Move.Preserves.value first
        (by simp only [reset,block,PivotCache.Move.Preserves]
            repeat' first | constructor | exact ne _ (by decide))

theorem strip_dest (ex : Exec strip s k t) : t.reg 35=s.reg 35 := by
  cases ex with
  | seq first last =>
    cases last with
    | seq go last =>
      refine (PivotCache.Move.Preserves.value last (by decide)).trans
        ((splice_ports go 35 (.inl (by decide))).trans ?_)
      exact PivotCache.Move.Preserves.value first (by decide)

theorem boot_ports (ex : Exec Nested.boot s k t) (i : Reg) (hi : 87 ≤ i.val) :
    t.reg i=s.reg i := by
  have ne (j : Reg) (h : j.val<87) : i ≠ j := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value ex
  simp only [Nested.boot,bootSetup,bootLoop,bootBody,Atom.grab,Pull.record,
    block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

structure Start (M : Bus b α) (T : Plan α) (s : State b) (pc a p d e : ℕ)
    (f : Frozen) (ss : List Seed) (caps : Budget) : Prop where
  ptr : s.reg 142=word b p
  count : s.reg 152=word b ss.length
  tokens : s.reg 4=word b d
  seeds : SeedRAM.Tape s p ss
  low : p+3*ss.length ≤ d
  space : d+4*ss.length ≤ T.start
  pcPtr : s.reg 87=word b pc
  todo : s.reg 89=word b (script M a T (full f) d).length
  cap₀ : s.reg 90=word b (caps false)
  cap₁ : s.reg 91=word b (caps true)
  capFit : ∀ i, caps i < 2^b
  text : image s pc (script M a T (full f) d)
  last : Lanes.Written s (pc+8*(script M a T (full f) d).length) [T.dst,e]
  bound : pc+8*(script M a T (full f) d).length+2 ≤ d
  dest : T.dst+2*(result (full f) (roots ss) caps).length ≤ T.stop
  ordered : T.start ≤ T.stop
  endAt : T.stop ≤ e
  fit : e+2*(result (full f) (roots ss) caps).length < 2^b
  width : 30 < 2^b
  valid : Valid M s d a caps T (full f) d (roots ss)

theorem setup (st : Start M T s pc a p d e f ss caps)
    (go : Exec Nested.boot s k t)
    (out : Pull.Output s t d (roots ss))
    (ct : (t.reg 5).val=(roots ss).length) :
    let u := execute beginLoop t
    let items := script M a T (full f) d
    Zone shield d T.start s u ∧ Tokens d (roots ss) u ∧
    Control u pc items.length caps ∧ image u pc items := by
  intro u items
  have room := st.space
  have low := st.bound
  have upper := st.fit
  have start := st.ordered
  have stop := st.endAt
  have fr : Zone shield d T.start s u := by
    refine ⟨fun z hz => out.2 z (by rw [roots_length];omega),?_⟩
    intro i hi _
    refine Eq.trans ?_ (boot_ports go i (by omega))
    exact PivotCache.Move.Preserves.value (block_exec beginLoop t)
      (by simp only [beginLoop,block,PivotCache.Move.Preserves]
          repeat' first | constructor | rintro rfl;revert hi;decide)
  refine ⟨fr,⟨written_same (s:=t) rfl out.1,ct⟩,?_,image_low st.text (a:=d)
    (by unfold items;omega) (by omega) (fun z hz => fr.mem z (.inl hz))⟩
  exact ⟨(boot_ports go 87 (by decide)).trans st.pcPtr,rfl,
    (boot_ports go 89 (by decide)).trans st.todo,(boot_ports go 90 (by decide)).trans st.cap₀,
    (boot_ports go 91 (by decide)).trans st.cap₁,st.width,by unfold items;omega,st.capFit⟩

theorem finish {out : Option (List Event)}
    (done : Atom.Concludes t e out) (dest : t.reg 35=word b e) :
    deliver (execute parser t) e out := by
  refine ⟨?_,dest,rfl⟩
  cases out with
  | none => exact done
  | some es =>
    refine ⟨done.1,done.2.1,?_⟩
    have tape := done.2.2
    clear done dest
    induction es generalizing e with
    | nil => trivial
    | cons x xs ih => exact ⟨tape.1,tape.2.1,ih tape.2.2⟩

def charge (M : Bus b α) (T : Plan α) (f : Frozen) (ss : List Seed) (caps : Budget) :=
  20*ss.length + price M caps T (full f) (roots ss) +
    15*(result (full f) (roots ss) caps).length+27

theorem exec (sound : Sound M load shield)
    (h : Ordered f) (ok : Correct f ss) (st : Start M T s pc a p d e f ss caps) :
    ∃ t k, Exec (code load) s k t ∧ k ≤ charge M T f ss caps ∧
      deliver t e (epoch caps f.dag ss [] []) ∧
      Zone (fun i => shield i ∧ i ≠ 162 ∧ i ≠ 164)
        d (e+2*(result (full f) (roots ss) caps).length) s t := by
  have room := st.space
  have low := st.bound
  have upper := st.fit
  have start := st.ordered
  have stop := st.endAt
  obtain ⟨t,j,go,le,wrt,len⟩ := boot_exec st.ptr st.count st.tokens st.seeds st.low (by omega)
  obtain ⟨fr,ts,regs,im⟩ := setup (shield:=shield) st go wrt len
  have body := valid_body sound st.valid h (root_fresh ss) (by omega) _ fr ts
  obtain ⟨u,k,path,hk,next,zone,pack,flag⟩ := body pc 0 (by rwa [Nat.zero_add]) im (by omega)
  have run := path.finish next
  have entire := fr.seq zone (by omega) start
  have adr := entire.old st.last (by change _+2 ≤ d;omega) (by omega)
  let v := execute trailer u
  have ptr : v.reg 34=word b T.dst := by
    change u.mem (u.reg 87)=_
    rw [next.addr];exact adr.1
  have dst : v.reg 35=word b e := by
    change u.mem (Bin.eval .add (u.reg 87) (u.reg 88))=_
    rw [next.addr,next.one,Parser.add];exact adr.2.1
  obtain ⟨y,n,ex,time,done,frame⟩ := final_tape (s:=v) (caps:=caps) h ok
    ⟨written_same (s:=u) rfl pack.1,pack.2⟩ flag ptr dst st.width (st.dest.trans stop) upper
  refine ⟨_,_,.seq go (.seq (block_exec _ _) (.seq run
    (.seq (block_exec _ _) (.seq ex (block_exec _ _))))),?_,
    finish done ((strip_dest ex).trans dst),⟨?_,?_⟩⟩
  · change j+(2+((k+1)+(3+(n+2)))) ≤ _
    unfold charge;omega
  · intro z hz
    exact (frame z (by omega)).trans (entire.mem z (by omega))
  · rintro i hi ⟨safe,no1,no2⟩
    have mem : (execute parser y).reg i=y.reg i :=
      PivotCache.Move.Preserves.value (block_exec _ _) ⟨no1,no2,trivial⟩
    rw [mem,strip_ports ex _ (by omega)]
    have mem' : v.reg i=u.reg i := PivotCache.Move.Preserves.value (block_exec trailer u)
      (by simp only [trailer,block,PivotCache.Move.Preserves]
          repeat' first | constructor | rintro rfl;revert hi;decide)
    rw [mem',entire.keep i hi safe]


theorem packed {T : Plan (Panel b)} (h : Ordered f) (ok : Correct f ss)
    (st : Start (single b load shield) T s pc a p d e f ss caps)
    (text : (code (.seq load Splice.command)).span < 2^b) :
    ∃ t k, run (compile (code (.seq load Splice.command))) k (word b 0) s = some t ∧
      k ≤ charge (single b load shield) T f ss caps+1 ∧ deliver t e (epoch caps f.dag ss [] []) ∧
      Zone (fun i => shield i ∧ i ≠ 162 ∧ i ≠ 164)
        d (e+2*(result (full f) (roots ss) caps).length) s t := by
  obtain ⟨t,k,go,hk,done,fr⟩ := exec (single_sound b load shield) h ok st
  exact ⟨t,_,go.run_compile text,by omega,done,fr⟩

end WMI.Search.Nested.Dispatch

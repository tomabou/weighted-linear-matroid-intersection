import WMI.SearchNavNative

/-! Visit each real interior separator once in directory order.
The callback is fixed code. Its one written slab is disjoint from
all committed panels, and from every unvisited panel. -/
namespace WMI.Search.Build.Nav.Sweep
open WMI.RAM WMI.Packed.Walk
variable {b : ℕ} {G : Grid b} {d U base stride : ℕ}
variable {s t orig : State b} {J : Reg → Prop} {Done : ℕ → State b → Prop}
variable {fee : ℕ → ℕ} {inner : Cmd}

def init : List Op := [.lit 35 1,.lit 32 1,.alu .sub 31 39 32]
def advance : List Op := [.alu .add 35 35 32,.alu .sub 31 31 32]

def body (inner : Cmd) := Cmd.seq Nav.code (.seq inner (block advance))
def code (inner : Cmd) := Cmd.seq (block init) (.loop 31 (body inner))

def addr (base stride i : ℕ) := base+i*stride
theorem addr_succ : addr base stride (i+1)=addr base stride i+stride := by
  unfold addr
  rw [Nat.add_mul,Nat.one_mul]
  omega

def bill (fee : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fee i+bill fee (i+1) n

def pins (J : Reg → Prop) (r : Reg) :=
  J r ∨ r=31 ∨ r=32 ∨ r=35 ∨ r=36 ∨ r=37 ∨ r=39

structure Stable (J : Reg → Prop) : Prop where
  navKeep : ∀ r, J r → Nav.Protected r
  counter : ∀ r, J r → r≠31 ∧ r≠32 ∧ r≠35

structure Args (G : Grid b) (s : State b) (d i n : ℕ) : Prop extends Nav.Header G s d i where
  left : s.reg 31=word b n
  one : s.reg 32=word b 1

def Slab (s t : State b) (base stride i : ℕ) :=
  ∀ a : Word b, a.val < addr base stride i ∨ addr base stride (i+1) ≤ a.val → t.mem a=s.mem a

def Untouched (s orig : State b) (base stride i : ℕ) :=
  ∀ a : Word b, a.val < addr base stride 1 ∨ addr base stride i ≤ a.val → s.mem a=orig.mem a

structure Service (G : Grid b) (d base stride : ℕ) (orig : State b)
    (J : Reg → Prop) (Done : ℕ → State b → Prop) (inner : Cmd) (fee : ℕ → ℕ) : Prop where
  stableRegs : Stable J
  each : ∀ {s : State b} i H L P, 0 < i → i < 2^G.height →
    PlaceAt G d (H+1) L P → i=L+2^H → Nav.Result G s i H L P →
    Untouched s orig base stride i → (∀ r, J r → s.reg r=orig.reg r) →
    ∃ t k, Exec inner s k t ∧ k ≤ fee i ∧ Done i t ∧ Slab s t base stride i ∧
      ∀ r, pins J r → t.reg r=s.reg r
  keep : ∀ {s t : State b} {i}, Done i s →
    (∀ r, J r → t.reg r=s.reg r) →
    (∀ a : Word b, a.val < addr base stride (i+1) → t.mem a=s.mem a) → Done i t

theorem pins_nav (stable : Stable J) (r : Reg) (h : pins J r) : Nav.Protected r := by
  rcases h with H|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stable.navKeep _ H
  all_goals unfold Nav.Protected;decide

theorem Args.move (A : Args G s d i n) (M : ∀ r, pins J r → t.reg r=s.reg r) :
    Args G t d i n := by
  exact ⟨⟨(M 35 (by unfold pins; tauto)).trans A.index,
    (M 36 (by unfold pins; tauto)).trans A.root,(M 37 (by unfold pins;tauto)).trans A.stride,
    (M 39 (by unfold pins;tauto)).trans A.whole⟩,
    (M 31 (by unfold pins;tauto)).trans A.left,(M 32 (by unfold pins;tauto)).trans A.one⟩

theorem kept_advance (h : Stable J) (i : Reg) (hi : J i) :
    (execute advance s).reg i=s.reg i := by
  have C := h.counter i hi
  apply WMI.Packed.Rows.saved (block_exec advance s)
  simp [advance,block,WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,C.1,C.2.2]

theorem next (A : Args G s d i (n+1)) (fit : n+1 < 2^b) :
    Args G (execute advance s) d (i+1) n := by
  refine ⟨⟨?_,A.root,A.stride,A.whole⟩,?_,A.one⟩
  · change Bin.eval .add (s.reg 35) (s.reg 32)=_
    rw [A.index,A.one,wAdd]
  · change Bin.eval .sub (s.reg 31) (s.reg 32)=_
    rw [A.left,A.one,wSub fit (by omega)]
    rfl

theorem loop_run {i n : ℕ} (D : Service G d base stride orig J Done inner fee)
    (B : Sized G U d) (A : Args G s d i n)
    (initial : Untouched s orig base stride i) (stable : ∀ r, J r → s.reg r=orig.reg r)
    (low : 0 < i) (span : i+n=2^G.height) (fit : 2^G.height < 2^b) :
    ∃ t k, Exec (.loop 31 (body inner)) s k t ∧
      k ≤ (14*G.height+12)*n+bill fee i n+1 ∧
      Args G t d (i+n) 0 ∧
      (∀ j, i ≤ j → j < i+n → Done j t) ∧
      (∀ r, J r → t.reg r=s.reg r) ∧
      (∀ a : Word b, a.val < addr base stride i ∨ addr base stride (i+n) ≤ a.val → t.mem a=s.mem a) := by
  induction n generalizing s i with
  | zero =>
    exact ⟨s,1,.stop A.left,by simp [bill],by simpa using A,by intro _ _ _;omega,fun _ _=>rfl,fun _ _=>rfl⟩
  | succ n ih =>
    have nz : s.reg 31≠word b 0 := by
      rw [A.left]
      exact wNonzero (by omega) (by omega)
    obtain ⟨v,j,H,L,P,nav,tidx,loc,idx,res,_,_,mem,navRegs⟩ :=
      Nav.finds_sized A.toHeader B low (by omega)
    have savedNav (r : Reg) (hr : pins J r) : v.reg r=s.reg r := navRegs r (pins_nav D.stableRegs r hr)
    obtain ⟨u,k,go,paid,marked,slab,saved⟩ := D.each i H L P low (by omega) loc idx res
      (fun a ha => (congrFun mem a).trans (initial a ha))
      (fun r hr => (savedNav r (.inl hr)).trans (stable r hr))
    let w := execute advance u
    have cur := next (A.move (fun r hr => (saved r hr).trans (savedNav r hr))) (by omega)
    have W : ∀ (a : Word b), a.val < addr base stride i ∨ addr base stride (i+1) ≤ a.val →
        w.mem a=s.mem a := fun a ha => (slab a ha).trans (congrFun mem a)
    have jkeep (r : Reg) (hr : J r) : w.reg r=s.reg r :=
      (kept_advance D.stableRegs r hr).trans ((saved r (.inl hr)).trans (savedNav r (.inl hr)))
    have highU : Untouched w orig base stride (i+1) := by
      intro a ha
      have E : addr base stride i ≤ addr base stride (i+1) := by rw [addr_succ];omega
      have F : addr base stride 1 ≤ addr base stride i := by unfold addr;gcongr;omega
      exact (W a (by omega)).trans (initial a (by omega))
    obtain ⟨t,e,tail,big,stop,all,stay,endMem⟩ := ih cur highU
      (fun r hr => (jkeep r hr).trans (stable r hr)) (by omega) (by omega)
    have eq : i+1+n=i+(n+1) := by omega
    rw [eq] at stop all endMem
    refine ⟨t,_,.more nz (.seq nav (.seq go (block_exec advance u))) tail,?_,stop,?_,?_,?_⟩
    · change 1+(j+(k+2))+1+e ≤ _
      simp only [bill,Nat.mul_succ]
      omega
    · intro a ha last
      by_cases hit : a=i
      · subst a
        apply D.keep marked
        · intro r hr
          exact (stay r hr).trans (kept_advance D.stableRegs r hr)
        · intro z hz
          exact endMem z (.inl hz)
      · exact all a (by omega) last
    · intro r hr
      exact (stay r hr).trans (jkeep r hr)
    · intro a ha
      have E : addr base stride i ≤ addr base stride (i+1) := by rw [addr_succ];omega
      have E' : addr base stride (i+1) ≤ addr base stride (i+(n+1)) := by unfold addr;gcongr;omega
      exact (endMem a (by omega)).trans (W a (by omega))


structure Start (G : Grid b) (s : State b) (d : ℕ) : Prop where
  root : s.reg 36=word b d
  stride : s.reg 37=word b G.step
  whole : s.reg 39=word b (2^G.height)

theorem start_args (H : Start G s d) (fit : 2^G.height < 2^b) :
    Args G (execute init s) d 1 (2^G.height-1) := by
  refine ⟨⟨rfl,H.root,H.stride,H.whole⟩,?_,rfl⟩
  change Bin.eval .sub (s.reg 39) (word b 1)=_
  rw [H.whole,wSub fit (Nat.two_pow_pos _)]

theorem kept_init (h : Stable J) (i : Reg) (hi : J i) :
    (execute init s).reg i=s.reg i := by
  have C := h.counter i hi
  apply WMI.Packed.Rows.saved (block_exec init s)
  simp [init,block,WMI.Packed.Rows.saves,WMI.Packed.Rows.silent,C.1,C.2.1,C.2.2]

theorem run (D : Service G d base stride s J Done inner fee) (B : Sized G U d)
    (H : Start G s d) (fit : 2^G.height < 2^b) :
    ∃ t k, Exec (code inner) s k t ∧
      k ≤ (14*G.height+12)*(2^G.height-1)+bill fee 1 (2^G.height-1)+4 ∧
      Args G t d (2^G.height) 0 ∧
      (∀ j, 0 < j → j < 2^G.height → Done j t) ∧
      (∀ r, J r → t.reg r=s.reg r) ∧
      (∀ a : Word b, a.val < addr base stride 1 ∨ addr base stride (2^G.height) ≤ a.val →
        t.mem a=s.mem a) := by
  let u := execute init s
  have count : 1+(2^G.height-1)=2^G.height := by have := Nat.two_pow_pos G.height;omega
  obtain ⟨t,k,loop,le,stop,all,stay,F⟩ := loop_run D B (start_args H fit)
    (by intro _ _;rfl) (fun r hr => kept_init D.stableRegs r hr) (by decide) count fit
  rw [count] at stop all F
  refine ⟨t,_,.seq (block_exec init s) loop,?_,stop,fun j p q => all j p q,?_,F⟩
  · change 3+k ≤ _
    omega
  · intro r hr
    exact (stay r hr).trans (kept_init D.stableRegs r hr)

end WMI.Search.Build.Nav.Sweep

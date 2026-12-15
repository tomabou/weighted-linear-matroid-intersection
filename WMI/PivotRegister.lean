import WMI.PivotMarkPulse

/-!
# Preparing the next live-seed call from the actual response

The outer digit occupies slot zero of the journal, and slots 1..3
are the parser's three-word return record. Slot 4 holds the current
deficit. It is separate from both the numerical leases and the
target mask. No iteration count is supplied as input. A hit deducts
exactly one; a restart retains it; the digit initializer installs r.
-/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin WMI.PivotCache.Twin.Journal
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y z : ℕ} {s t v : State b}
  {A : Problem F r n} {m : Match A d (i+1)} {u : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B : Twin.Book F r n}

inductive Mode where
  | boot | win | miss

structure StateIn (s : State b) (r n charge low time a : ℕ) (mode : Mode) : Prop where
  row : s.mem (word b 0)=word b r
  col : s.mem (word b 1)=word b n
  values : match mode with
    | .boot => charge=r ∧ low=0 ∧ time=1
    | .win => s.mem (word b (a+4))=word b (charge+1) ∧ charge+1<2^b ∧
      s.reg 141=word b low ∧ s.reg 226=word b time
    | .miss => s.mem (word b (a+4))=word b charge ∧ low=0 ∧ time=2*(n+r+r)

structure StateOut (s : State b) (r n charge low time a p Q : ℕ) : Prop where
  image : s.mem (word b (a+4))=word b charge
  args : SeedRAM.Args s ⟨SlotsInit.index false r n,keybase r n,p,r,n+r,low,0,charge,time⟩
  lhs : s.reg 178=word b (SlotsInit.inv false r n)
  rhs : s.reg 179=word b (SlotsInit.inv true r n)
  queue : s.reg 163=word b Q
  head : s.reg 165=word b (p+3*r)
  mask : s.reg 167=word b (a+5)

private theorem pins (run : Exec (Twin.prepare j) s k t) (hd : Header s n)
    (i : Reg) (hi : i=24 ∨ i=226) : t.reg i=s.reg i := by
  cases run with
  | seq a z =>
    cases z with
    | seq m c =>
      obtain rfl := Parser.run_block a
      obtain rfl := Parser.run_block m
      obtain rfl := Parser.run_block c
      have := (position_exec j (s:=execute SeedRAM.ColdStart.position s) (N:=n) hd).2.2
      rcases hi with rfl|rfl
      all_goals exact this _ (by decide) (by decide) (by decide) (by decide)

def locate (j y z : ℕ) : Cmd :=
  .seq (.op (.mov 24 141)) (.seq (Twin.prepare y)
    (.seq (block (position z)) (.seq (.op (.mov 163 90)) (block (position j)))))

def layout : List Op :=
  [.lit 165 3,.alu .mul 165 165 102,.alu .add 165 142 165,
   .lit 166 4,.alu .add 166 90 166,.alu .add 167 166 89]

def update : Mode → List Op
  | .boot => [.store 166 143]
  | .win => [.load 143 166,.alu .sub 143 143 89,.store 166 143,.mov 141 24,.mov 144 226]
  | .miss => [.load 143 166,.alu .add 144 140 102,.alu .add 144 144 144]

def code (j y z : ℕ) (mode : Mode) :=
  Cmd.seq (locate j y z) (.seq (block layout) (block (update mode)))

structure Fixed (s v : State b) (r n a p Q : ℕ) : Prop where
  job : SeedRAM.Args v ⟨SlotsInit.index false r n,keybase r n,p,r,n+r,0,0,r,1⟩
  lhs : v.reg 178=word b (SlotsInit.inv false r n)
  rhs : v.reg 179=word b (SlotsInit.inv true r n)
  queue : v.reg 163=word b Q
  atCell : Bank.At v a
  low : v.reg 24=s.reg 141
  top : v.reg 226=s.reg 226
  mem : v.mem=s.mem

theorem located (row : s.mem (word b 0)=word b r) (col : s.mem (word b 1)=word b n)
    (j y z : ℕ) :
    ∃ v, Exec (locate j y z) s (j+y+z+55) v ∧
      Fixed s v r n (ptr j n) (ptr y n) (ptr z n) := by
  let w := s.put 24 (s.reg 141)
  obtain ⟨u,go,mem,arg,lhs,rhs⟩ := Twin.header_hooks (show w.mem (word b 0)=word b r from row) col y
  have col' : Header u n := by unfold Header;rw [mem];exact col
  let x := execute (position z) u
  let x' := x.put 163 (x.reg 90)
  obtain ⟨q,qm,qr⟩ := position_exec z col'
  have col'' : Header x' n := by
    change (execute (position z) u).mem (word b 1) = _
    rw [qm];exact col'
  obtain ⟨a,am,ar⟩ := position_exec j col''
  let v := execute (position j) x'
  have len (i : ℕ) : (position i).length=i+6 := by
    simp only [position,List.length_append,AspectGate.power_length,show Bank.move.length=4 from rfl,
      List.length_cons,List.length_nil]
    omega
  have fg : Exec (locate j y z) s (1+(y+41+((position z).length+(1+(position j).length)))) v :=
    .seq .op (.seq go (.seq (block_exec _ _) (.seq .op (block_exec _ _))))
  rw [len,len,show 1+(y+41+(z+6+(1+(j+6))))=j+y+z+55 by omega] at fg
  have keep (i : Reg) (h₀ : i≠89) (h₁ : i≠90) (h₂ : i≠185) (h₃ : i≠203) (h₄ : i≠163) :
      v.reg i=u.reg i :=
    (ar i h₀ h₁ h₂ h₃).trans ((State.put_ne x _ h₄).trans (qr i h₀ h₁ h₂ h₃))
  refine ⟨v,fg,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,
    (ar 163 (by decide) (by decide) (by decide) (by decide)).trans q.2,a,?_,?_,
    am.trans (qm.trans mem)⟩
  all_goals rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact arg.labels | exact arg.rows | exact arg.limit | exact arg.low |
    exact arg.dest | exact arg.deficit | exact arg.top | exact arg.keys | exact arg.cut | exact lhs | exact rhs | exact pins go (show Header w n from col) 24 (by decide) | exact pins go (show Header w n from col) 226 (by decide)

def cost (j y z : ℕ) (mode : Mode) := j+y+z+55+(layout.length+(update mode).length)

variable {charge low time : ℕ} {mode : Mode}

set_option maxHeartbeats 1200000 in
theorem exec (H : StateIn s r n charge low time (ptr j n) mode) (y z : ℕ) :
    ∃ t, Exec (code j y z mode) s (cost j y z mode) t ∧
      StateOut t r n charge low time (ptr j n) (ptr y n) (ptr z n) ∧
      (∀ x, x≠word b (ptr j n+4) → t.mem x=s.mem x) := by
  obtain ⟨v,go,V⟩ := located H.row H.col j y z
  let w := execute layout v
  have head : w.reg 165=word b (ptr y n+3*r) := by
    change Bin.eval .add (v.reg 142) (Bin.eval .mul (word b 3) (v.reg 102))=_
    rw [V.job.dest,V.job.rows,wMul,wAdd]
  have addr : w.reg 166=word b (ptr j n+4) := by
    change Bin.eval .add (v.reg 90) (word b 4)=_
    rw [V.atCell.2,wAdd]
  have mask : w.reg 167=word b (ptr j n+5) := by
    change Bin.eval .add (w.reg 166) (v.reg 89)=_
    rw [addr,V.atCell.1,wAdd]
  have reg := V.job
  let t := execute (update mode) w
  refine ⟨t,.seq go (.seq (block_exec _ _) (block_exec _ _)),?_⟩
  have mem : w.mem=s.mem := V.mem
  have h := H.values
  cases mode with
  | boot =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨⟨?_,⟨reg.labels,reg.rows,reg.limit,reg.low,reg.dest,reg.deficit,reg.top,reg.keys,reg.cut⟩,V.lhs,V.rhs,V.queue,head,mask⟩,?_⟩
    · change (w.write (w.reg 166) (v.reg 143)).mem _=_
      rw [addr,reg.deficit,State.write_eq]
    · intro x hx
      change (w.write (w.reg 166) (v.reg 143)).mem _=_
      rw [addr,State.write_ne _ _ hx,mem]
  | win =>
    obtain ⟨read,fit,cur,clk⟩ := h
    have val : Bin.eval .sub (w.mem (w.reg 166)) (v.reg 89)=word b charge := by
      rw [mem,addr,read,V.atCell.1,wSub fit (by omega),Nat.add_sub_cancel]
    refine ⟨⟨?_,⟨reg.labels,reg.rows,reg.limit,V.low.trans cur,reg.dest,val,V.top.trans clk,
      reg.keys,reg.cut⟩,V.lhs,V.rhs,V.queue,head,mask⟩,?_⟩
    · change (w.write (w.reg 166) (Bin.eval .sub (w.mem (w.reg 166)) (v.reg 89))).mem _=_
      rw [val,addr,State.write_eq]
    · intro x hx
      change (w.write (w.reg 166) (Bin.eval .sub (w.mem (w.reg 166)) (v.reg 89))).mem _=_
      rw [addr,State.write_ne _ _ hx,mem]
  | miss =>
    obtain ⟨read,rfl,rfl⟩ := h
    have val : w.mem (w.reg 166)=word b charge := by rw [addr,mem,read]
    refine ⟨⟨(congrFun mem _).trans read,⟨reg.labels,reg.rows,reg.limit,reg.low,reg.dest,val,?_,reg.keys,reg.cut⟩,
        V.lhs,V.rhs,V.queue,head,mask⟩,fun x _ => congrFun mem x⟩
    change Bin.eval .add (Bin.eval .add (v.reg 140) (v.reg 102))
      (Bin.eval .add (v.reg 140) (v.reg 102)) = _
    rw [reg.limit,reg.rows,wAdd,wAdd,two_mul]

end WMI.PivotCache.Rebase.Register

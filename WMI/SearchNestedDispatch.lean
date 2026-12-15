import WMI.SearchAtomReusable
import WMI.SearchNestedSeed

/-!
# Fixed RAM dispatcher for arbitrary-depth calls

A cut has two static child projections, two return merges and one
crossing. Leaves have a single command. The eight-word instruction
records contain only geometry and arena addresses, never the number
of packets or hits. r24 and r28 are determined by execution. r87..91
hold the next instruction, stride unit, count and local caps.
-/
namespace WMI.Search.Nested.Dispatch
open WMI.RAM WMI.Search.Cut WMI.Search.Splice WMI.Search.Cross WMI.Search.RouteRAM
variable {f : Frozen} {top : ℕ} {xs : List Token} {ys zs : List Packet} {caps : Budget}
variable {b i j k l p q d a e c h n m pc : ℕ} {s t u : State b} {load : Cmd}

inductive Stage
 | pull
 | leaf
 | join (rows : Bool)
 | cross
 deriving DecidableEq

structure Line where
  action : Stage
  input : ℕ
  arg : ℕ
  parm : ℕ
  dest : ℕ

def Line.encode (x : Line) : List ℕ :=
  [(decide (x.action=.pull)).toNat,(decide (x.action=.leaf)).toNat,
   (decide (x.action=.join false)).toNat,(decide (x.action=.join true)).toNat,
   x.input,x.arg,x.parm,x.dest]

def fetch : List Op :=
  [.load 15 87,.alu .add 87 87 88,.load 16 87,.alu .add 87 87 88,
   .load 17 87,.alu .add 87 87 88,.load 18 87,.alu .add 87 87 88,
   .load 0 87,.alu .add 87 87 88,.load 2 87,.alu .add 87 87 88,
   .load 3 87,.alu .add 87 87 88,.load 4 87,.alu .add 87 87 88,
   .alu .sub 89 89 88,.mov 1 24]

def pullCmd := Cmd.seq Pull.code (.op (.mov 24 5))
def cap (r : Reg) := Cmd.seq (block [.mov 21 r,.mov 22 90,.mov 23 91]) Trim.code
def leafCmd := Cmd.seq (block [.mov 20 2,.mov 5 4,.mov 4 3]) <|
    .seq (Atom.Reuse.code true) (cap 3)
def joinCmd (rows : Bool) := Cmd.seq (block [.mov 20 4,.mov 3 24]) <|
    .seq (RouteRAM.code rows) (cap 5)
def crossCmd (load : Cmd) := Cmd.seq (.op (.mov 34 0)) <|
    .seq load (.op (.mov 24 80))

def act (load : Cmd) : Stage → Cmd
  | .pull => pullCmd
  | .leaf => leafCmd
  | .join rows => joinCmd rows
  | .cross => crossCmd load

def choose (load : Cmd) :=
  Cmd.branch 15 pullCmd (.branch 16 leafCmd
    (.branch 17 (joinCmd false) (.branch 18 (joinCmd true) (crossCmd load))))
def step (load : Cmd) := Cmd.seq (block fetch) (choose load)
def loop (load : Cmd) := Cmd.loop 89 (step load)

structure Control (s : State b) (pc n : ℕ) (caps : Budget) : Prop where
  addr : s.reg 87=word b pc
  one : s.reg 88=word b 1
  count : s.reg 89=word b n
  left : s.reg 90=word b (caps false)
  right : s.reg 91=word b (caps true)
  width : 30 < 2^b
  length : n < 2^b
  limits : ∀ i, caps i < 2^b

def Kept (s t : State b) := ∀ i : Reg, 87 ≤ i.val → i.val ≤ 91 → t.reg i=s.reg i

theorem Control.keep (h : Control s pc n caps) (f : Kept s t) :
    Control t pc n caps :=
  ⟨(f _ (by decide) (by decide)).trans h.addr,(f _ (by decide) (by decide)).trans h.one,
   (f _ (by decide) (by decide)).trans h.count,(f _ (by decide) (by decide)).trans h.left,
   (f _ (by decide) (by decide)).trans h.right,h.width,h.length,h.limits⟩

structure Decoded (s : State b) (x : Line) : Prop where
  pull : s.reg 15=word b (decide (x.action=.pull)).toNat
  leaf : s.reg 16=word b (decide (x.action=.leaf)).toNat
  fst : s.reg 17=word b (decide (x.action=.join false)).toNat
  snd : s.reg 18=word b (decide (x.action=.join true)).toNat
  input : s.reg 0=word b x.input
  count : s.reg 1=s.reg 24
  arg : s.reg 2=word b x.arg
  parm : s.reg 3=word b x.parm
  dest : s.reg 4=word b x.dest

variable {x : Line}

theorem decode (regs : Control s pc (n+1) caps)
    (data : Lanes.Written s pc x.encode) :
    let u := execute fetch s
    Control u (pc+8) n caps ∧ Decoded u x := by
  intro u
  have small := regs.length
  have ptr := regs.addr
  have one := regs.one
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,_⟩ := data
  have tracking : Control u (pc+8) n caps := by
    refine ⟨?_,regs.one,?_,regs.left,regs.right,regs.width,by omega,regs.limits⟩
    · simp [u,fetch,Op.exec,State.put,ptr,one,Parser.add]
    · change Bin.eval .sub (s.reg 89) (s.reg 88)=_
      rw [regs.count,one,Parser.sub (by omega) small,Nat.add_sub_cancel]
  refine ⟨tracking,?_,?_,?_,?_,?_,rfl,?_,?_,?_⟩
  all_goals
    simp [u,fetch,Op.exec,State.put,ptr,one,Parser.add]
    assumption

theorem branch (h : Decoded s x) (width : 30 < 2^b)
    (run : Exec (act load x.action) s k t) :
    ∃ j, Exec (choose load) s j t ∧ j ≤ k+5 := by
  have one : word b 1 ≠ word b 0 := Emit.nz (by decide) (by omega)
  obtain ⟨a0,a1,a2,a3,_⟩ := h
  cases e : x.action <;> rw [e] at a0 a1 a2 a3 run
  · exact ⟨_,.yes (a0 ▸ one) run,by omega⟩
  · exact ⟨_,.no a0 (.yes (a1 ▸ one) run),by omega⟩
  · rename_i rows
    cases rows
    · exact ⟨_,.no a0 (.no a1 (.yes (a2 ▸ one) run)),by omega⟩
    · exact ⟨_,.no a0 (.no a1 (.no a2 (.yes (a3 ▸ one) run))),by omega⟩
  · exact ⟨_,.no a0 (.no a1 (.no a2 (.no a3 run))),by omega⟩

inductive Steps (load : Cmd) : State b → ℕ → State b → Prop
  | stop (s : State b) : Steps load s 0 s
  | more {s t u : State b} {i j : ℕ} (h : (s : State b).reg 89 ≠ word b 0)
      (run : Exec (step load) s i t) (next : Steps load t j u) :
      Steps load s (1+i+1+j) u

theorem Steps.seq (x : Steps load s i t) (y : Steps load t j u) :
    Steps load s (i+j) u := by
  induction x with
  | stop => rwa [Nat.zero_add]
  | more h run _ ih => rw [Nat.add_assoc];exact .more h run (ih y)

theorem Steps.finish (x : Steps load s i t) (post : Control t pc 0 caps) :
    Exec (loop load) s (i+1) t := by
  induction x with
  | stop => exact .stop post.count
  | more h run _ ih => rw [Nat.add_assoc];exact .more h run (ih post)

theorem fire (regs : Control s pc (n+1) caps)
    (data : Lanes.Written s pc x.encode) (run : Exec (act load x.action) (execute fetch s) j t)
    (fr : Kept (execute fetch s) t) :
    ∃ k, Steps load s k t ∧ k ≤ j+25 ∧ Control t (pc+8) n caps := by
  obtain ⟨ready,dec⟩ := decode regs data
  obtain ⟨i,ex,le⟩ := branch dec regs.width run
  have room := regs.length
  have live : s.reg 89 ≠ word b 0 := by rw [regs.count];exact Emit.nz (by omega) room
  refine ⟨_,.more live (.seq (block_exec _ _) ex) (.stop _),?_,ready.keep fr⟩
  change 1+(18+i)+1+0 ≤ _
  omega

end WMI.Search.Nested.Dispatch


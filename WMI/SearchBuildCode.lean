import WMI.SearchBuildPorts

/-! # The stackless complete-tree traversal command -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {shield' : Reg → Prop}
variable {G : Grid b}
variable {ls rs : List Line} {up : Bool} {w : Reg} {regs : List Reg}

def flags : List Op :=
  [.alu .eq 61 54 47,.alu .eq 62 54 52,.alu .band 63 53 54]

def leaf : List Op :=
  [.mov 60 50,.alu .add 50 50 40,.alu .sub 61 50 42,.lit 55 1]
def leafRegs : List Reg := [46,47,46,46,60,50,43,61]

def descend : List Op :=
  [.alu .shr 54 54 47,.alu .add 53 53 54,
   .alu .add 61 53 53,.alu .add 61 45 61,.load 61 61,
   .mov 60 50,.alu .add 50 50 40]
def downRegs : List Reg := [47,46,46,46,60,44,61,50]

def parent : List Op :=
  [.alu .mul 64 48 54,.alu .sub 64 64 49,.alu .mul 64 64 40,
   .alu .sub 64 50 64]

def upper : List Op :=
  [.mov 60 50,.alu .add 61 50 40,.alu .add 62 61 40,
   .alu .add 50 62 40,.alu .add 62 62 41,
   .alu .add 63 53 53,.alu .add 63 45 63,.alu .add 63 63 47,.load 63 63,
   .alu .sub 53 53 54,.alu .add 65 53 53,.alu .add 65 45 65,.load 65 65,.lit 55 0]
def upperRegs : List Reg := [46,46,47,46,64,60,46,61,46,46,46,46,61,63,46,62,
   47,46,46,46,62,44,65,50]

def lower : List Op :=
  [.alu .add 64 64 41,.mov 60 50,.alu .add 50 50 40,.alu .add 54 54 54]
def lowerRegs : List Reg := [46,46,46,47,64,60,46,50]

def action (ops : List Op) (regs : List Reg) :=
  Cmd.seq (block ops) (block (emit regs))

def tick : Cmd := .seq (block flags) (.branch 55
   (.branch 62 (.op (.lit 56 0))
     (.seq (block parent) (.branch 63 (action upper upperRegs) (action lower lowerRegs))))
   (.branch 61 (action leaf leafRegs) (action descend downRegs)))
def loop := Cmd.loop 56 tick

theorem Args.pure {v : Bool} (args : Args G s p pc j h up) (same : Same s t) (mem : t.mem=s.mem)
    (cur : Cursor t q pc i k v) : Args G t q pc i k v :=
  ⟨args.toFixed.keep same,cur,args.low,by rw [mem];exact args.dir⟩

theorem Emitted.before (same : Same s t) (mem : t.mem=s.mem)
    (go : Emitted t u pc ls) : Emitted s u pc ls :=
  ⟨go.records,fun _ hz => (go.memory _ hz).trans (congrFun mem _),
    fun _ hr => (go.pins _ hr).trans (same _ hr)⟩

theorem same_flags (s : State b) : Same s (execute flags s) := by
  intro r hr
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [flags,block,PivotCache.Move.Preserves]
  repeat' first | constructor | rintro rfl;revert hr;unfold Care;decide

theorem Args.flags_ok (args : Args G s p pc j h up)
    (bound : j+2^h ≤ 2^G.height) :
    let t := execute flags s
    Args G t p pc j h up ∧
    t.reg 61=word b (if 2^h=1 then 1 else 0) ∧
    t.reg 62=word b (if 2^h=2^G.height then 1 else 0) ∧
    t.reg 63=word b (j &&& 2^h) := by
  intro t
  have fit := args.fit
  have pos : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  have wh : 2^h < 2^b := by omega
  refine ⟨args.pure (same_flags s) rfl
    ⟨args.pos,args.out,args.idx,args.width,args.back⟩,?_,?_,?_⟩
  · change Bin.eval .eq (s.reg 54) (s.reg 47)=_
    rw [args.width,args.unit,Bin.eval,word_exact wh,word_exact (by omega : 1 < 2^b)]
  · change Bin.eval .eq (s.reg 54) (s.reg 52)=_
    rw [args.width,args.total,Bin.eval,word_exact wh,word_exact (by omega : 2^G.height < 2^b)]
  · change Bin.eval .band (s.reg 53) (s.reg 54)=_
    rw [args.width,args.idx,Bin.eval,word_exact wh,word_exact (by omega : j < 2^b)]

theorem same_parent (s : State b) : Same s (execute parent s) := by
  intro r hr
  apply PivotCache.Move.Preserves.value (block_exec _ _)
  simp only [parent,block,PivotCache.Move.Preserves]
  repeat' first | constructor | rintro rfl;revert hr;unfold Care;decide

theorem Args.parent_ok (args : Args G s (p+delta G h) pc j h true)
    (bound : j+2^h ≤ 2^G.height) (space : p+delta G h < 2^b) :
    let t := execute parent s
    Args G t (p+delta G h) pc j h true ∧ t.reg 64=word b p := by
  intro t
  have fit := args.fit
  have pos : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  refine ⟨args.pure (same_parent s) rfl
    ⟨args.pos,args.out,args.idx,args.width,args.back⟩,?_⟩
  change Bin.eval .sub (s.reg 50)
    (Bin.eval .mul (Bin.eval .sub (Bin.eval .mul (s.reg 48) (s.reg 54))
      (s.reg 49)) (s.reg 40))=_
  rw [args.pos,args.six,args.four,args.width,args.step,Trials.mul,
    Parser.sub (by omega) (by omega),show 6*2^h-4=span h+1 by unfold span;omega,Trials.mul]
  change Bin.eval .sub (word b (p+delta G h)) (word b (delta G h))=_
  rw [Parser.sub (by omega) space,Nat.add_sub_cancel]

end WMI.Search.Build

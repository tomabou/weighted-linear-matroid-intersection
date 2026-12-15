import WMI.SearchRebaseShift
import WMI.SearchGatherHeader

/-! # Decoding the workspace record immediately preceding the active-seed tape -/
namespace WMI.Search.Build.Rebase
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z x y : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {ss : List Seed} {J : Trials.Job} {origin : State b}
variable {R : ℕ → ℕ → ℕ}

structure Atlas where
  step : ℕ
  offset : ℕ
  n : ℕ
  atoms : ℕ
  ranks : ℕ
  height : ℕ
  stride : ℕ
  rom : ℕ
  count : ℕ
  dist : ℕ

variable {D : Atlas}

def Atlas.fields (D : Atlas) (base : ℕ) :=
  [D.step,D.offset,8*D.n,D.atoms,D.ranks,2^D.height,base,D.stride,D.rom,D.count,D.dist]

def book (s : State b) (D : Atlas) (base p : ℕ) :=
  22≤p ∧ Lanes.Written s (p-22+9) (D.fields base)

def registers : List Reg := [40,41,42,43,44,52,45,54,53,56,50]

def fetch : List Op :=
  [.lit 142 3,.alu .add 142 165 142,.load 142 142,.lit 152 4,.alu .add 152 165 152,
   .load 152 152,.lit 92 22,.alu .sub 92 142 92]

def applyShift : List Op :=
  [.alu .mul 54 54 170,.alu .add 45 45 54,.mov 55 45,.alu .add 51 45 56,
   .alu .add 50 51 50,.lit 57 1]

def prologue : List Op := fetch ++ Gather.readers false 0 registers ++ applyShift

structure Pins (s : State b) (D : Atlas) (p n a : ℕ) : Prop where
  ptr : s.reg 142=word b p
  num : s.reg 152=word b n
  step : s.reg 40=word b D.step
  offset : s.reg 41=word b D.offset
  marks : s.reg 42=word b (8*D.n)
  atoms : s.reg 43=word b D.atoms
  ranks : s.reg 44=word b D.ranks
  geometry : s.reg 45=word b a
  total : s.reg 52=word b (2^D.height)
  pos : s.reg 50=word b (a+D.count+D.dist)
  out : s.reg 51=word b (a+D.count)

theorem fetch_exec (arch : Archive J s p ss) (low : 22≤p) (fit : p<2^b) :
    let t := execute fetch s
    t.reg 142=word b p ∧ t.reg 152=word b ss.length ∧ t.reg 92=word b (p-22) := by
  intro t
  have pos : t.reg 142=word b p := by
    change s.mem (Bin.eval .add (s.reg 165) (word b 3))=_
    rw [arch.header.ptr,Parser.add,arch.pos]
  refine ⟨pos,?_,?_⟩
  · change s.mem (Bin.eval .add (s.reg 165) (word b 4))=_
    rw [arch.header.ptr,Parser.add,arch.count]
  · change Bin.eval .sub (t.reg 142) (word b 22)=_
    rw [pos,Parser.sub low fit]

theorem shifted {w : State b}
    (ptr : w.reg 142=word b p) (num : w.reg 152=word b n)
    (values : Trials.Values w registers (D.fields J.base))
    (stage : w.reg 170=word b h) :
    let t := execute applyShift w
    Pins t D p n (J.base+D.stride*h) ∧
    Ports t D.rom D.count (D.stride*h) (J.base+D.stride*h) ∧ t.mem=w.mem := by
  have shift : Bin.eval .mul (w.reg 54) (w.reg 170)=word b (D.stride*h) := by
    rw [stage,show w.reg 54=word b D.stride from values.2.2.2.2.2.2.2.1,mul]
  have addr : Bin.eval .add (w.reg 45) (word b (D.stride*h))=word b (J.base+D.stride*h) := by
    rw [show w.reg 45=word b J.base from values.2.2.2.2.2.2.1,Parser.add]
  have start : Bin.eval .add (w.reg 45) (Bin.eval .mul (w.reg 54) (w.reg 170))=
      word b (J.base+D.stride*h) := by rw [shift,addr]
  have pc : Bin.eval .add (word b (J.base+D.stride*h)) (w.reg 56)=
      word b (J.base+D.stride*h+D.count) := by
    rw [show w.reg 56=word b D.count from values.2.2.2.2.2.2.2.2.2.1,Parser.add]
  intro t
  refine ⟨⟨ptr,num,
    values.1,values.2.1,values.2.2.1,values.2.2.2.1,values.2.2.2.2.1,start,
    values.2.2.2.2.2.1,?_,?_⟩,⟨values.2.2.2.2.2.2.2.2.1,shift,start,
    values.2.2.2.2.2.2.2.2.2.1,rfl⟩,rfl⟩
  · change Bin.eval .add (Bin.eval .add (Bin.eval .add (w.reg 45)
      (Bin.eval .mul (w.reg 54) (w.reg 170))) (w.reg 56)) (w.reg 50)=_
    rw [start,pc,show w.reg 50=word b D.dist from values.2.2.2.2.2.2.2.2.2.2.1,Parser.add]
  · change Bin.eval .add (Bin.eval .add (w.reg 45)
      (Bin.eval .mul (w.reg 54) (w.reg 170))) (w.reg 56)=_
    rw [start,pc]

theorem decoded (arch : Archive J s p ss) (info : book s D J.base p)
    (fit : p<2^b) (trial : s.reg 170=word b h) :
    let t := execute prologue s
    Pins t D p ss.length (J.base+D.stride*h) ∧
    Ports t D.rom D.count (D.stride*h) (J.base+D.stride*h) ∧ t.mem=s.mem := by
  let v := execute fetch s
  obtain ⟨ptr,num,pre⟩ := fetch_exec arch info.1 fit
  have words : Lanes.Written v (p-22+Gather.beginAt false+0) (D.fields J.base) :=
    Splice.written_same (s:=s) rfl info.2
  obtain ⟨values,mem,keep⟩ := Gather.readers_load false (rs:=registers) (by decide)
    (by decide) rfl pre words
  simp only [prologue,execute_append]
  generalize hw : execute (Gather.readers false 0 registers) (execute fetch s) = w at *
  have stage : v.reg 170=word b h := trial
  have pi : w.reg 142=word b p := (keep 142 (by decide)).trans ptr
  have ni : w.reg 152=word b ss.length := (keep 152 (by decide)).trans num
  have si : w.reg 170=word b h := (keep 170 (by decide)).trans stage
  obtain ⟨args,ports,fr⟩ := shifted (J:=J) (D:=D) pi ni values si
  exact ⟨args,ports,fr.trans mem⟩

end WMI.Search.Build.Rebase

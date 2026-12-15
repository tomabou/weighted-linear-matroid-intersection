import WMI.TensorMinorExec
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.PivotCache WMI.TensorPrune

namespace WMI.TensorMinorCheck

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def e := (ZMod.finEquiv 5).toEquiv.symm.trans (Equiv.swap 0 4)

def input : State 16 :=
  let s := State.start fun _ => word 16 777
  let t := ([4,4,1,2,2,0,4,1] : List Nat).zipIdx.foldl
    (fun s (v,j) => s.write (word 16 (100+j)) (word 16 v)) s
  ([(95,600),(210,100),(211,200),(212,300),(213,400),(214,500),
    (215,2),(216,4),(217,0),(202,0),(203,1),(174,FieldInit.times 5 600),
    (175,FieldInit.minus 5 600),(176,5),(188,FieldInit.inverse 5 600)] : List (Reg × Nat)).foldl
      (fun s (r,v) => s.put r (word 16 v)) t

def result : Option (Nat × State 16) := do
  let s ← run (compile (FieldInit.code e)) (4*FieldInit.span 5+1) (word 16 0) input
  let c := compile (SelectLoop.command e)
  let k ← (List.range (SelectLoop.ticks 2 4 4+2)).find? (fun k => (run c k (word 16 0) s).isSome)
  let t ← run c k (word 16 0) s
  return (k,t)

def words (base size : Nat) (s : State 16) :=
  (List.range size).map (fun i => (s.mem (word 16 (base+i))).val)

-- Zero, independent, dependent, independent: keep original rows 1 and 3.
#guard (result.map fun (_,t) => (t.reg 202).val) == some 2
#guard (result.map fun (_,t) => words 500 3 t) == some [1,3,777]
#guard (result.map fun (_,t) => words 400 3 t) == some [0,1,777]
#guard (result.map fun (_,t) => words 300 5 t) == some [1,2,4,1,777]
#guard (result.map fun (_,t) => words 100 8 t) == some [4,4,1,2,2,0,4,1]
#guard (result.map fun (k,_) => k) == some 415

end WMI.TensorMinorCheck

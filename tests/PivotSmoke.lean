import WMI.PivotFlush
import Mathlib.Data.ZMod.Basic

open WMI.RAM WMI.PivotCache
open WMI.PivotCache.Word (query)

namespace WMI.PivotSmoke

def F2 := (ZMod.finEquiv 2).toEquiv.symm.trans (Equiv.swap 0 1)

def set (s : State 16) (z : Reg) (x : Nat) := s.put z (word 16 x)

def start : State 16 :=
  let s := State.start (fun x => word 16 (if x.val = 20 ∨ x.val = 22 ∨ x.val = 24 ∨ x.val = 25 then 0 else 1))
  set s 95 60

def install : Option (State 16) :=
  run (compile (FieldInit.code F2)) (4*FieldInit.span 2+1) (word 16 0) start

def globals (s : State 16) (i j k : Nat) : State 16 :=
  [(71,2),(74,3),(75,30),(76,40),(77,20),(78,i),(80,FieldInit.inverse 2 60),(81,FieldInit.minus 2 60),
    (82,1),(83,0),(85,k),(87,1),(88,2),(89,FieldInit.times 2 60),(93,j),(94,FieldInit.plus 2 60),(95,2)].foldl
      (fun s (z,x) => set s z x) s

def first : Option (State 16) := do
  let s ← install
  run (compile Sweep.pivot) (Sweep.clocks 2 3 0+1) (word 16 0) (globals s 0 2 0)

def second : Option (State 16) := do
  let s ← first
  run (compile Sweep.pivot) (Sweep.clocks 2 3 1+1) (word 16 0) (globals s 1 0 1)

def decoded (s : State 16) (k : Nat) : Option (List Nat) :=
  (List.range 6).mapM fun z => do
    let b := ([(71,2),(72,z/3),(73,z%3),(74,3),(75,30),(76,40),(77,20),
      (62,k),(64,2),(65,FieldInit.plus 2 60),(66,FieldInit.times 2 60)] : List (Reg × Nat)).foldl (fun s (r,x) => set s r x) s
    let t ← run (compile query) (15*k+11) (word 16 0) b
    pure (1 - (t.reg 63).val)

#guard (compile Sweep.pivot).length == 127
#guard (first.bind (decoded · 1)) == some [1,0,1,1,1,0]
#guard (second.bind (decoded · 2)) == some [0,1,1,1,1,0]
#guard (second.map (fun s => (s.reg 85).val)) == some 2
#guard (second.map (fun s => (List.range 6).map ((s.mem ∘ word 16 ∘ (20+·)) · |>.val))) ==
  some [0,1,0,1,0,0]

end WMI.PivotSmoke

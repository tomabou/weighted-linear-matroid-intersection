import WMI.StepPriorityRows

open WMI.RAM WMI.StepTranspose WMI.PivotCache
namespace WMI.PriorityRowsSmoke

def raw : List Nat := [0,3,1,2,2,1,3,0,1,2,0,3,2,1,1,2,3,0]

def init : State 16 :=
  let s := State.start fun _ => word 16 777
  let v := raw.zipIdx.foldl (fun a (x,j) => a.write (word 16 (80+j)) (word 16 x)) s
  let p := ([2,0,1] : List Nat).zipIdx.foldl (fun a (x,j) => a.write (word 16 (120+j)) (word 16 x)) v
  (p.put 198 (word 16 130)).put 199 (word 16 3)

def t : Option (State 16) := do
  let u ← run (compile IndexCopy.iota) 22 (word 16 0) init
  let args : List (Reg × Nat) := [(185,2),(186,1),(199,80),(200,120),(201,130),(202,3),
    (203,3),(204,6),(205,2),(206,200)]
  let v := args.foldl (fun a (r,x) => a.put r (word 16 x)) u
  run (compile PriorityRows.command) (PriorityRows.ticks 2 1 3 5+1) (word 16 0) v

def dump (p n : Nat) (s : State 16) := (List.range n).map fun i => (s.mem (word 16 (p+i))).val

#guard t.map (dump 200 18) == some [2,1,1,2,3,0,0,3,1,2,2,1,3,0,1,2,0,3]
#guard t.map (dump 80 18) == some raw
#guard t.map (dump 130 3) == some [0,1,2]

#print axioms PriorityRows.compiled

end WMI.PriorityRowsSmoke

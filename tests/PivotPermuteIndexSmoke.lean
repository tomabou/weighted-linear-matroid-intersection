import WMI.PivotPermuteIndex

open WMI.RAM WMI.PivotCache.Position

namespace WMI.PivotPermuteIndexSmoke

def s : State 16 :=
  let init := State.start fun _ => word 16 777
  let taped := ([2,0,4,1,3] : List Nat).zipIdx.foldl
    (fun a (label,j) => a.write (word 16 (100+j)) (word 16 label)) init
  ([(93,4),(95,100),(97,5),(99,200)] : List (Reg × Nat)).foldl
    (fun a (r,x) => a.put r (word 16 x)) taped

def t : Option (State 16) := do
  let i ← run (compile init) 44 (word 16 0) s
  run (compile (Cmd.seq (block [Op.lit 93 4]) (block code))) 4 (word 16 0) i

def dump (p n : Nat) (a : State 16) := (List.range n).map fun j => (a.mem (word 16 (p+j))).val

#guard t.map (dump 200 5) == some [1,3,0,4,2]
#guard t.map (dump 100 5) == some [2,0,4,1,3]
#guard t.map (fun a => (a.reg 93).val) == some 2
#guard t.map (fun a => (a.mem (word 16 205)).val) == some 777

#print axioms make_inverse
#print axioms lookup

end WMI.PivotPermuteIndexSmoke

import WMI.StepTransposeTailCold
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.StepTranspose
namespace WMI.StepTransposePlanesSmoke

def packets : List Nat := [1,1,3,2,3,0,3,0,1,3,3,3]
def init : State 16 :=
  let s := State.start fun _ => word 16 777
  let t := packets.zipIdx.foldl (fun st (x,k) =>
    (st.write (word 16 (80+2*k)) (word 16 x)).write (word 16 (81+2*k)) (word 16 (x^^^3))) s
  ([(6,80),(7,200),(8,3),(9,5),(12,350),(13,2),(16,2),(17,1),(255,123)] :
    List (Reg × Nat)).foldl (fun st (r,x) => st.put r (word 16 x)) t

def exe := run (compile (Planes.code 2)) 1867 (word 16 0) init
def mem (addresses : List Nat) (s : State 16) := addresses.map fun a => (s.mem (word 16 a)).val
def out := [1,3,2,3,3,2,2,2,1,3,1,2]
#guard exe.map (mem ((List.range 12).map fun i => 200+2*i)) == some out
#guard exe.map (mem ((List.range 12).map fun i => 201+2*i)) == some (out.map fun a => a^^^3)
#guard exe.map (mem [199,224,79,104,349,352]) == some [777,777,777,777,777,777]

def masked : Option (State 16) := do
  let s ← exe
  let A : List (Reg × Nat) := [(239,202),(240,1),(241,2),(232,5),(233,4),(234,1)]
  let t := A.foldl (fun st (r,x) => st.put r (word 16 x)) s
  let e := (ZMod.finEquiv 2).toEquiv.symm.trans (Equiv.swap 0 1)
  run (compile (TailRows.code e)) (TailRows.ticks 2 5+1) (word 16 0) t

-- Last active row-packet lanes are preserved, absent lanes have the field
-- zero code (plane 1). The extra padded output row remains irrelevant.
#guard masked.map (mem [202,203,206,207,210,211,214,215,218,219,222,223]) ==
  some [1,2,1,2,0,3,0,3,1,2,2,1]

def coldMasked : Option (State 16) := do
  let s ← exe
  let e := (ZMod.finEquiv 2).toEquiv.symm.trans (Equiv.swap 0 1)
  run (compile (TailRows.cold e)) 141 (word 16 0) s

#guard coldMasked.map (mem [202,203,206,207,210,211,214,215,218,219,222,223]) ==
  some [1,2,1,2,0,3,0,3,1,2,2,1]

#print axioms Planes.compiled
#print axioms TailRows.exec

end WMI.StepTransposePlanesSmoke

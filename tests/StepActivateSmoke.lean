import WMI.StepActivate
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.PivotCache
namespace WMI.StepActivateSmoke

def f2 := (ZMod.finEquiv 2).toEquiv.symm.trans (Equiv.swap 0 1)

def init : State 16 :=
  let s := State.start fun _ => word 16 777
  let A : List (Reg × Nat) := [(12,106),(13,3),(15,2),(17,2),(18,1),(85,1),(99,71)]
  let rows : List Nat := [1,2,3,0,3,0,1,2]
  let v := rows.zipIdx.foldl (fun st (x,k) => st.write (word 16 (136+k)) (word 16 x)) s
  A.foldl (fun st (r,v) => st.put r (word 16 v)) v

def t := run (compile (StepActivate.code f2)) 90 (word 16 0) init

def readRegs (zs : List Reg) (s : State 16) := zs.map fun z => (s.reg z).val
def readMem (ns : List ℕ) (s : State 16) := ns.map fun n => (s.mem (word 16 n)).val

#guard t.map (readRegs [85,99,212,213,214,215,216,217,218,219,222,255]) ==
  some [0,71,136,2,148,4,106,6,118,4,2,178]
#guard t.map (readMem [135,136,137,138,139,140,141,142,143,144]) ==
  some [777,1,2,3,0,3,0,1,2,777]
#guard t.map (readMem [157,170,171,172]) == some [777,0,1,777]

#print axioms StepActivate.ready

end WMI.StepActivateSmoke

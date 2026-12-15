import WMI.StepColumnRank

namespace WMI.StepColumnRankSmoke
open WMI.RAM WMI.StepTranspose
def input : State 32 :=
  let s := State.start (fun _ => word 32 9903)
  let b := ([3,1,3,5,0,1] : List Nat).zipIdx.foldl
    (fun t (v,j) => t.write (word 32 (201+8*j)) (word 32 v)) s
  ((b.put 240 (word 32 201)).put 241 (word 32 6)).put 242 (word 32 700)

def nsteps := ColumnRank.ticks 6
def out := run (compile ColumnRank.order) (nsteps+1) (word 32 0) input

#guard (run (compile ColumnRank.order) nsteps (word 32 0) input).isNone
#guard out.isSome
#guard (out.map fun s => ([700,701,702,703,704,705] : List ℕ).map
  (fun a => (s.mem (word 32 a)).val)) == some [3,0,2,1,5,4]
#guard (out.map fun s => ([201,209,217,225,233,241,699,730] : List ℕ).map
  (fun a => (s.mem (word 32 a)).val)) == some [3,1,3,5,0,1,9903,9903]
#print axioms ColumnRank.order_exec
end WMI.StepColumnRankSmoke

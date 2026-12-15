import WMI.TensorGatherBlock
open WMI.RAM WMI.TensorPrune.GatherBlock
namespace WMI.Tests.TensorGatherBlock
def input : State 8 :=
  ([(206,32),(207,110),(208,90),(209,2),(211,4),(215,60),(216,90),(242,3)] :
    List (Reg × Nat)).foldl (fun s (r,x) => s.put r (word 8 x))
    (State.start (fun a => word 8 ((([
      (32,129),(33,70),(34,131),(35,68),
      (36,70),(37,129),(38,68),(39,131),
      (60,3),(61,1),(62,4),(63,5)] : List (Nat × Nat)).lookup a.val).getD 99)))

def result : Option (List Nat × List Nat × List Nat) := do
  let p := compile (code 2)
  let k ← (List.range 650).find? (fun k => (RAM.run p k (word 8 0) input).isSome)
  let t ← RAM.run p k (word 8 0) input
  let m := fun a => (t.mem (word 8 a)).val
  return ([110,111,112,113,114,115].map m,[90,91,92,93,94,95].map m,
    [32,39,60,63,89,96,109,116].map m)

#guard result == some ([1,0,1,0,1,0],[0,1,1,1,1,2],[129,131,3,5,99,99,99,99])
#print axioms WMI.TensorPrune.GatherBlock.from_counted
end WMI.Tests.TensorGatherBlock

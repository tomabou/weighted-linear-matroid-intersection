import WMI.TensorIndexPairs
open WMI.RAM WMI.TensorPrune.IndexPairs
namespace WMI.Tests.TensorIndexPairs
def S (n : Nat) : State 8 :=
  (((State.start fun a => word 8 (if a.val=60 then n else if a.val=61 then 1 else
    if a.val=62 then 17 else if a.val=63 then 254 else 99)).put
    215 (word 8 60)).put 216 (word 8 75)).put 242 (word 8 7)

def probe (n : Nat) : Option (List Nat × List Nat × List Nat) := do
  let k ← (List.range 501).find? (fun k => (RAM.run (compile code) k (word 8 0) (S n)).isSome)
  let t ← RAM.run (compile code) k (word 8 0) (S n)
  let m := fun a => (t.mem (word 8 a)).val
  return ([75,76,77,78,79,80].map m,[60,61,62,63].map m,[74,81].map m)
#guard probe 3 == some ([0,1,2,3,36,2],[3,1,17,254],[99,99])
#guard probe 0 == some ([99,99,99,99,99,99],[0,1,17,254],[99,99])
#print axioms WMI.TensorPrune.IndexPairs.from_counted
end WMI.Tests.TensorIndexPairs

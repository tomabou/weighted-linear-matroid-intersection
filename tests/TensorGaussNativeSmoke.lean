import WMI.TensorGatherSetup
import WMI.TensorGaussScan
import WMI.TensorGaussStep
import Mathlib.Algebra.Field.ZMod
open WMI.RAM WMI.TensorPrune
namespace WMI.Tests.TensorGaussNative
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def e := (ZMod.finEquiv 5).toEquiv.symm.trans (Equiv.swap 0 4)

def selectInput : State 12 :=
  let s := State.start (fun _ => word 12 777)
  let s := [4,4,1,2,2,0,4,1].zipIdx.foldl (fun s (v,j) =>
    s.write (word 12 (104+j)) (word 12 v)) s
  let s := s.write (word 12 60) (word 12 2)
  ([(171,53),(172,54),(173,100),(175,60),(176,4),(220,55),(230,56)] :
    List (Reg × Nat)).foldl (fun s (r,x) => s.put r (word 12 x)) s

def selectProbe : Option (List Nat × List Nat × List Nat) := do
  let p := compile (GatherSetup.minorCode e)
  let k ← (List.range 1300).find? (fun k => (run p k (word 12 0) selectInput).isSome)
  let t ← run p k (word 12 0) selectInput
  let g := GatherSetup.geo 5 100 4 2
  let r := fun i : Reg => (t.reg i).val
  let m := fun i => (t.mem (word 12 i)).val
  return ([202,171,172,220,230].map r,[g.out,g.out+1,104,107,60].map m,[99,g.inv+5].map m)

def scanProbe (hit : Bool) : Option (List Nat) := do
  let s := State.start (fun a => word 12 (if a.val=118 ∧ hit then 2 else 4))
  let s := ([(150,102),(151,8),(152,0),(153,4)] : List (Reg × Nat)).foldl
    (fun s (r,x) => s.put r (word 12 x)) s
  let p := compile (GaussScan.code e)
  let k ← (List.range 60).find? (fun k => (run p k (word 12 0) s).isSome)
  let t ← run p k (word 12 0) s
  return ([158,152,150].map fun r => (t.reg r).val)

#guard selectProbe == some ([2,53,54,55,56],[1,3,4,2,2],[777,777])
#guard scanProbe true == some [1,2,118]
#guard scanProbe false == some [0,4,134]
#print axioms WMI.TensorPrune.GatherSetup.run_minor
#print axioms WMI.TensorPrune.GaussScan.find
#print axioms WMI.TensorPrune.Gauss.Good.advance
end WMI.Tests.TensorGaussNative

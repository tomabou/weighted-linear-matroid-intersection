import WMI.TensorGaussInverse
import WMI.TensorGatherSetup
import Mathlib.Algebra.Field.ZMod
open WMI.RAM WMI.TensorPrune
namespace WMI.Tests.TensorGaussInverse
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def e := (ZMod.finEquiv 5).toEquiv.symm.trans (Equiv.swap 0 4)

def input (n : Nat) : State 12 :=
  let s := State.start (fun _ => word 12 777)
  let s := [4,2,1,4,1,3,4,1].zipIdx.foldl (fun s (v,j) =>
    s.write (word 12 (500+j)) (word 12 v)) s
  ([(95,100),(162,500),(163,n),(171,53),(172,54),(174,150),(175,180),(188,255),
    (220,55),(230,56)] : List (Reg × Nat)).foldl (fun s (r,v) => s.put r (word 12 v)) s

def probe (n : Nat) : Option (List Nat × List Nat × List Nat) := do
  let s ← run (compile (GatherSetup.romCode e)) (8*WMI.PivotCache.FieldInit.span 5+2)
    (word 12 0) (input n)
  let p := compile (GaussControl.inverseCode e)
  let k ← (List.range 1300).find? (fun k => (run p k (word 12 0) s).isSome)
  let t ← run p k (word 12 0) s
  let r := fun i : Reg => (t.reg i).val
  let m := fun i => (t.mem (word 12 i)).val
  return ([(162 : Reg),163,171,172,174,175,188,220,230].map r,
    (List.range 8).map (fun j => m (500+j)),[499,512].map m)

-- K=[0,2;1,3], I*K=1 implies I=[1,1;3,0]. Encoded 0 is 4, not zero.
#guard probe 2 == some ([500,2,53,54,150,180,255,55,56],[1,4,1,1,4,1,3,4],[777,777])
#guard probe 0 == some ([500,0,53,54,150,180,255,55,56],[4,2,1,4,1,3,4,1],[777,777])
#print axioms WMI.TensorPrune.GaussControl.inverse_exec
end WMI.Tests.TensorGaussInverse

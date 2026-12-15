import WMI.TensorSchurCoeffBridge
import WMI.TensorGaussInverse
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.TensorPrune
namespace WMI.TensorSchurCoeffBridgeSmoke

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def e := (ZMod.finEquiv 5).toEquiv.symm.trans (Equiv.swap 0 4)

-- Selected columns [2,0], with the stacked U/V slab. The selector
-- discovers [1,2] and K=[[2,4],[1,3]], then RAM inversion computes
-- J=[[4,3],[2,1]]. RAM multiplies V=[[1,0],[2,3],[4,1]] by J.
def input : State 16 :=
  let s := State.start (fun _ => word 16 777)
  let t := ([2,0,1] : List Nat).zipIdx.foldl
    (fun a (v,j) => a.write (word 16 (40+j)) (word 16 v)) s
  let v := ([4,4,2,0,1,3,1,4,2,3,0,1] : List Nat).zipIdx.foldl
    (fun a (v,j) => a.write (word 16 (104+j)) (word 16 v)) t
  ([(171,700),(172,701),(173,100),(175,40),(176,3),(220,900),(237,937)] : List (Reg × Nat)).foldl
    (fun s (r,v) => s.put r (word 16 v)) v

def augInv := compile (.seq (AugmentBridge.command e) (GaussControl.inverseCode e))
def invOut := run augInv 1571 (word 16 0) input
def coeff := compile (SchurCoeffBridge.command e)
def out := invOut.bind (fun v => run coeff 313 (word 16 0) v)
def short := invOut.bind (fun v => run coeff 312 (word 16 0) v)
def outZ := (run augInv 822 (word 16 0) (input.write (word 16 40) (word 16 0))).bind
  (fun v => run coeff 12 (word 16 0) v)

def mem (ns : List ℕ) (s : State 16) := ns.map fun n => (s.mem (word 16 n)).val
def regs (rs : List Reg) (s : State 16) := rs.map fun r => (s.reg r).val

#guard out.map (mem [302,303,304,305,306,307]) == some [0,3,0,0,3,3]
#guard out.map (mem [110,111,112,113,114,115,127,128,292,293,296,297,308]) ==
  some [1,4,2,3,0,1,1,2,0,3,2,1,777]
#guard out.map (regs [122,123,124,162,163,171,172,220,237,238,239]) ==
  some [302,3,2,290,2,700,701,900,937,100,3]
#guard short.isNone
#guard outZ.map (mem [266,267]) == some [777,777]
#guard outZ.map (regs [122,123,124,171,172,238,239]) == some [266,3,0,700,701,100,3]
#print axioms SchurCoefficients.compiled
#print axioms SchurCoeffBridge.compiled

end WMI.TensorSchurCoeffBridgeSmoke

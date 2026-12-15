import WMI.TensorAugmentBridge
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.TensorPrune
namespace WMI.TensorAugmentBridgeSmoke

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def e := (ZMod.finEquiv 5).toEquiv.symm.trans (Equiv.swap 0 4)

-- Actual selector first skips the zero row, then discovers rows 1 and 2
-- of [[0,0],[2,4],[1,3]]; no chosen-row tape is given here.
def input : State 16 :=
  let s := State.start (fun _ => word 16 777)
  let t := ([2,0,1] : List Nat).zipIdx.foldl
    (fun a (v,j) => a.write (word 16 (40+j)) (word 16 v)) s
  let v := ([4,4,2,0,1,3] : List Nat).zipIdx.foldl
    (fun a (v,j) => a.write (word 16 (104+j)) (word 16 v)) t
  ([(171,700),(172,701),(173,100),(175,40),(176,3),
    (220,900),(230,930),(231,931),(232,932),(233,933),(234,934),(235,935),(236,936),(237,937)] :
    List (Reg × Nat)).foldl (fun s (r,v) => s.put r (word 16 v)) v

def program := compile (AugmentBridge.command e)
def out := run program 1094 (word 16 0) input
def emptyOut := run program 801 (word 16 0) (input.write (word 16 40) (word 16 0))

def mem (ns : List ℕ) (s : State 16) := ns.map fun n => (s.mem (word 16 n)).val
def regs (rs : List Reg) (s : State 16) := rs.map fun r => (s.reg r).val

#guard out.map (mem [127,128,290,291,292,293,294,295,296,297]) ==
  some [1,2,2,0,1,4,1,3,4,1]
#guard out.map (mem [104,105,106,107,108,109,287,298]) ==
  some [4,4,2,0,1,3,3,777]
#guard out.map (regs [162,163,171,172,174,175,188,202,220,230,231,232,233,234,235,236,237,238,239]) ==
  some [290,2,700,701,180,210,285,2,900,930,931,932,933,934,935,936,937,100,3]
-- Zero selected columns: selector and augmentation run but no word in
-- the empty augmented-square region is written.
#guard emptyOut.map (regs [162,163,171,172,202,230,237]) == some [266,0,700,701,0,930,937]
#guard emptyOut.map (mem [266,267]) == some [777,777]
#print axioms AugmentBridge.compiled

end WMI.TensorAugmentBridgeSmoke

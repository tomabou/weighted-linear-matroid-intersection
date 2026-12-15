import WMI.TensorAugment
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.TensorPrune
namespace WMI.TensorAugmentSmoke

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def e5 := (ZMod.finEquiv 5).toEquiv.symm.trans (Equiv.swap 0 4)

def data : List Nat := [0,1,2,0,3,4,1,2]

def boot (k : Nat) : State 16 :=
  let s := State.start fun _ => word 16 777
  let m := data.zipIdx.foldl (fun st (x,j) => st.write (word 16 (80+j)) (word 16 x)) s
  let t := (m.write (word 16 110) (word 16 3)).write (word 16 111) (word 16 1)
  ([(160,80),(161,110),(162,200),(163,k),(171,700),(172,701),(174,444),(175,445),
    (188,502),(220,900),(237,999)] : List (Reg × Nat)).foldl
      (fun st (r,x) => st.put r (word 16 x)) t

def out (k : Nat) := run (compile (Augment.code e5)) (Augment.ticks k+1) (word 16 0) (boot k)
def read (p n : Nat) (s : State 16) := (List.range n).map fun j => (s.mem (word 16 (p+j))).val
def regs (items : List Reg) (s : State 16) := items.map fun r => (s.reg r).val

-- Two nontrivially selected rows 3 and 1, field zero is encoded as 4.
#guard (out 2).map (read 200 8) == some [1,2,1,4,2,0,4,1]
#guard (out 2).map (read 80 8) == some data
#guard (out 2).map (read 110 2) == some [3,1]
#guard (out 2).map (read 208 1) == some [777]
#guard (out 2).map (regs [171,172,174,175,188,220,237]) == some [700,701,444,445,502,900,999]

-- Zero-width case halts with exactly six body instructions and no stores.
#guard (out 0).map (read 200 8) == some (List.replicate 8 777)
#guard (out 0).map (read 80 8) == some data
#guard (out 0).map (regs [171,172,220,237]) == some [700,701,900,999]

#print axioms Augment.compiled
#print axioms Augment.Image.read_aug

end WMI.TensorAugmentSmoke

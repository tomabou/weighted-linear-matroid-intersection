import WMI.TensorDivide

open WMI.RAM WMI.TensorPrune.Divide

namespace WMI.TensorDivideCheck

def input (n d : Nat) : State 8 :=
  ((State.start fun a => a).put 240 (word 8 n)).put 242 (word 8 d)

def probe (n d : Nat) : Option (Nat × Nat) := do
  let c := compile whole
  let s := input n d
  let k ← (List.range 145).find? (fun k => (run c k (word 8 0) s).isSome)
  let t ← run c k (word 8 0) s
  return ((t.reg 243).val,(t.reg 244).val)

#guard probe 0 1 == some (0,0)
#guard probe 1 255 == some (0,1)
#guard probe 255 1 == some (255,0)
#guard probe 255 17 == some (15,0)
#guard probe 245 17 == some (14,7)
#guard probe 254 255 == some (0,254)
#guard probe 255 128 == some (1,127)

end WMI.TensorDivideCheck

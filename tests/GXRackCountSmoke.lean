import WMI.GXRackCount

open WMI.RAM WMI.GX.Net.Physical
namespace WMI.Tests.GXRackCount

def probe (b r n k : ℕ) : Option (List Nat × Nat) := do
  let s := ([(102,r),(140,n),(141,19),(165,23),(226,29),(234,31)] : List (Reg × Nat)).foldl
    (fun z (j,x) => z.put j (word b x)) (State.start fun _ => word b 117)
  let t ← run (compile RackCount.code) k (word b 0) s
  return ([1,102,133,134,135,136,140,141,165,226,234].map fun j => (t.reg j).val,
    (t.mem (word b 12)).val)

#guard probe 16 3 49 149 == some ([8,3,4,1,12,16,49,19,23,29,31],117)
#guard (probe 16 3 49 148).isNone
#guard probe 8 1 0 85 == some ([4,1,0,1,8,8,0,19,23,29,31],117)
#guard (probe 8 1 0 84).isNone
#print axioms WMI.GX.Net.Physical.RackCount.execution

end WMI.Tests.GXRackCount

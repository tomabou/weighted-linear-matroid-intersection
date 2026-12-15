import WMI.CostWideEnough

open WMI.RAM WMI.Cost.WideOuter
namespace WMI.Tests.CostWideEnough

def guardCode := compile (.seq (block Enough.test)
  (.branch 248 (block Enough.reject) (.op (.lit 2 23))))

def probe (r k fuel : ℕ) : Option (List Nat × List Nat) := do
  let start := State.start (fun _ => word 12 111)
  let s := ((start.write (word 12 0) (word 12 r)).write (word 12 700) (word 12 k)).put 191 (word 12 700)
  let t ← run guardCode fuel (word 12 0) s
  return ([0,1,700].map fun a => (t.mem (word 12 a)).val,[2,191].map fun j => (t.reg j).val)

#guard probe 3 2 9 == some ([0,111,2],[0,700])
#guard (probe 3 2 8).isNone
#guard probe 3 3 7 == some ([3,111,3],[23,700])
#guard (probe 3 3 6).isNone
#print axioms WMI.Cost.WideOuter.Enough.wide_exec

end WMI.Tests.CostWideEnough

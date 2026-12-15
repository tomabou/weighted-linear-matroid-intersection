import WMI.GXCompactTrial

/-! The queue pointer must grow with the *original* word width,
not the number of retained columns. All other live pins are sentinels.
The fifth instruction is the halt. -/
namespace WMI.Tests.GXCompactQueue
open WMI.RAM WMI.PivotCache.Rebase.Register.Generic

def probe (b fuel : ℕ) : Option (Nat × List Nat × Nat) := do
  let pins : List Reg := [100,102,140,141,142,143,144,145,146,165,167,178,179]
  let s := pins.foldl (fun s j => s.put j (word b j.val))
    ((State.start (fun _ => word b 41)).put 163 (word b 27))
  let t ← run (compile (block queueLift)) fuel (word b 0) s
  return ((t.reg 163).val,pins.map (fun j => (t.reg j).val),(t.mem (t.reg 163)).val)

def expected (q : ℕ) := some (q,[100,102,140,141,142,143,144,145,146,165,167,178,179],41)
#guard probe 8 5 == expected 127
#guard probe 32 5 == expected 2147483647
#guard probe 128 5 == expected 170141183460469231731687303715884105727
#guard (probe 8 4).isNone
#guard (probe 128 4).isNone

#print axioms WMI.PivotCache.Rebase.Register.Generic.lift_value
#print axioms WMI.PivotCache.Rebase.Register.Preflight.compact_trial

end WMI.Tests.GXCompactQueue

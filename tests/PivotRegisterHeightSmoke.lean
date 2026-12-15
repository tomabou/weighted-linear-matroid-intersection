import WMI.PivotRegisterHeight
namespace WMI.Tests.NativeHeight
open WMI.RAM WMI.PivotCache.Rebase.Register
def probe (b r n k : ℕ) : Option (List Nat) := do
  let s₀ := State.start fun z : Word b => word b (if z.val=0 then r else if z.val=1 then n else 117)
  let s := ([(190,27),(191,13),(192,19),(246,31),(247,9)] : List (Reg × Nat)).foldl
    (fun z (j,x) => z.put j (word b x)) s₀
  let t ← run (compile (Height.code 0)) k (word b 0) s
  return [190,191,192,246,247].map (fun j => (t.reg j).val) ++ [(t.mem (word b 12)).val]

#guard probe 8 1 1 39 == some [27,13,19,0,1,117]
#guard (probe 8 1 1 38).isNone
#guard probe 16 2 4096 91 == some [27,13,19,0,1,117]
-- A bare selector is total even just beyond the polynomial boundary.
-- This instance would be routed to the wide branch by the aspect gate.
#guard probe 16 2 4097 91 == some [27,13,19,3,8,117]
-- Genuine middle aspect: (2^17)^12 < n and (floor(log₂ n))² < r.
#guard probe 220 (2^17) (2^205) 879 == some [27,13,19,7,128,117]
#guard (probe 220 (2^17) (2^205) 878).isNone
#print axioms Height.exec
#print axioms Dyadic.canonical
end WMI.Tests.NativeHeight

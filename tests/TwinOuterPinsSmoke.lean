import WMI.TwinOuterPins

namespace WMI.TwinOuterPinsSmoke
open WMI.RAM WMI.PivotCache.Twin
open WMI.PivotCache

def input : State 16 :=
  let s := (State.start (fun _ => word 16 43210)).write (word 16 1) (word 16 6)
  (((s.put 190 (word 16 65533)).put 191 (word 16 610)).put 192 (word 16 700)).put 193 (word 16 555)

def scratch : Cmd := block
  [.lit 190 11,.lit 191 22,.lit 192 33,.lit 39 513,.store 39 192]

def vm := compile (OuterPins.wrap 3 scratch)
def out := run vm 34 (word 16 0) input

#guard out.map (fun t => ([190,191,192,193] : List Reg).map fun r => (t.reg r).val) ==
  some [65533,610,700,555]
#guard out.map (fun t => ([509,510,511,512,513,514] : List ℕ).map fun i => (t.mem (word 16 i)).val) ==
  some [43210,610,700,65533,33,43210]
#guard (run vm 33 (word 16 0) input).isNone
#print axioms OuterPins.wrap_exec
#print axioms OuterPins.after_period
#print axioms TwinDual.PlaceFixed.room
#print axioms WMI.GX.Net.Physical.Book.Link.Build.Rack.before_tier
end WMI.TwinOuterPinsSmoke

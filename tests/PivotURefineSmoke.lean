import WMI.PivotURefine
import Mathlib.Data.ZMod.Basic

open WMI.RAM WMI.PivotCache

namespace WMI.PivotURefineSmoke

def F2 := (ZMod.finEquiv 2).toEquiv.symm.trans (Equiv.swap 0 1)

def image : State 16 :=
  let U := UCall.area 100 2 2 3 2
  let G := UCall.geom 16 100 2 2 3 2
  let s := State.start fun _ => word 16 777
  let tape : List (Nat × Nat) := [(100,0),(103,1),(G.pL,65535),(G.pL+1,0),
    (G.pL+G.sL,0),(G.pL+G.sL+1,65535),
    (G.pR,3),(G.pR+1,0),(G.pR+2,0),(G.pR+3,3),
    (G.pR+G.sR,2),(G.pR+G.sR+1,1),(G.pR+G.sR+2,1),(G.pR+G.sR+3,2),
    (G.addr,1),(G.addr+1,2),(G.addr+2,1),(G.addr+3,2),
    (G.addr+G.ds,2),(G.addr+G.ds+1,1),(G.addr+G.ds+2,1),(G.addr+G.ds+3,2)]
  let u := tape.foldl (fun s (a,x) => s.write (word 16 a) (word 16 x)) s
  let args : List (Reg × Nat) := [(85,1),(95,U.sub),(100,10),(101,11),(102,12),(103,0),(104,14),(141,41),(163,63),(165,65),
    (170,70),(178,78),(179,79),(251,51),(252,52),(212,G.addr),(213,2),(214,G.scratch),
    (215,G.ds),(216,G.pL),(217,G.sL),(218,G.pR),(219,G.sR),(222,2),(239,0),(240,1),(255,G.offset.val)]
  args.foldl (fun s (z,v) => s.put z (word 16 v)) u

def final : Option (State 16) := do
  let s ← run (compile (FieldInit.code F2)) (4*FieldInit.span 2+1) (word 16 0) image
  run (compile (URefine.commit F2)) (URefine.ticks 2 2 1+2+1) (word 16 0) s

def result (vals : List Nat) (s : State 16) : List Nat :=
  vals.map fun z => (s.mem (word 16 z)).val

-- Old U and new U: raw coefficients are [1,0] and [0,1] in reversed coding.
#guard (final.map (result [100,103,101,104])) == some [0,1,1,0]
-- New broadcast cells encode the same value in every physical lane.
#guard (final.map (result [108,109,114,115])) == some [0,65535,65535,0]
-- Physical V (including its padded tail) and baseline are untouched.
#guard (final.map (result [118,119,120,121,136,137,140,141])) == some [3,0,0,3,1,2,2,1]
-- The count is published only after the new scalar and plane U have been written.
#guard (final.map (fun s => ([85,103,239,240] : List Reg).map fun z => (s.reg z).val)) == some [2,0,0,1]

-- The already written V row, its padding and both caller-reserved scratch packets survive.
#guard (final.map (result [122,123,124,125,148,149,150,151])) == some [2,1,1,2,777,777,777,777]
#guard (final.map (fun s => ([100,101,102,103,104,141,163,165,170,178,179,251,252] : List Reg).map
  fun z => (s.reg z).val)) == some [10,11,12,0,14,41,63,65,70,78,79,51,52]

#print axioms URefine.step
#print axioms URefine.cost_bound

end WMI.PivotURefineSmoke

import WMI.SearchLeafMatePhase

open WMI.RAM WMI.Search.LeafCursor.MateTape
open WMI.PivotCache WMI.PivotCache.Seed WMI.PivotCache.Rebase WMI.Cost

namespace WMI.Search.LeafCursor.MateTape.Smoke

def input : State 16 :=
  let start : State 16 := State.start (fun _ => word 16 44444)
  let base := keybase 1 2
  let wt := (First.layout 1 2).wt
  let inv := SlotsInit.inv false 1 2
  let natCells : List (ℕ×ℕ) := [(0,1),(1,2),(inv,0),(inv+1,1),(inv+2,2)]
  let intCells : List (ℕ×Int) := [(wt,20),(wt+1,4),(wt+2,1),(base,13),(base+4,-7),
    (base+8,-3),(base+12,-6),(base+16,-2),(base+20,0)]
  let T := natCells.foldl (fun s (a,v) => s.write (word 16 a) (word 16 v)) start
  let U := intCells.foldl (fun s (a,v) => s.write (word 16 a) (Signed.enc 16 v)) T
  let rr : List (Reg×ℕ) := [(234,300),(52,52),(90,90),(91,91),(141,141),(163,163),(165,165),(170,170),(178,178),(179,179),(220,220),(225,225)]
  rr.foldl (fun s (a,v) => s.put a (word 16 v)) U

def program := compile native
def out := WMI.RAM.run program 157 (word 16 0) input
#guard (WMI.RAM.run program 156 (word 16 0) input).isNone
#guard out.isSome
#guard (out.map fun s => ([299,300,301,302,303,304,305,306,307,308] : List ℕ).map
  (fun a => (s.mem (word 16 a)).val)) == some [44444,0,1,1,0,0,0,0,0,44444]
#guard (out.map fun s => ([52,90,91,141,163,165,170,178,179,220,225] : List Reg).map
  (fun a => (s.reg a).val)) == some [52,90,91,141,163,165,170,178,179,220,225]
#print axioms phase_exec

end WMI.Search.LeafCursor.MateTape.Smoke

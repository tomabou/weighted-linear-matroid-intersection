import WMI.SearchLeafSweep

namespace WMI.Search.LeafCursor.Smoke
open WMI.RAM Native

def input : State 16 :=
  let s := State.start (fun _ => word 16 45321)
  let vals : List (ℕ × ℕ) := [(20,1),(21,2),(22,5),
    (50,0),(54,1),(58,2),(62,0),(66,4),(70,4),
    (100,0),(102,3),(104,7),(121,0),(122,1),(125,1)]
  let t := vals.foldl (fun u (a,v) => u.write (word 16 a) (word 16 v)) s
  let rr : List (Reg × ℕ) := [(51,1),(52,2),(53,100),(54,3),(55,0),
    (60,20),(61,3),(62,50),(63,120),(64,300),(65,600),(66,1),(67,4),(68,32)]
  rr.foldl (fun u (a,v) => u.put a (word 16 v)) t

def code := compile Native.scan
def out := run code 237 (word 16 0) input
#guard (run code 236 (word 16 0) input).isNone
#guard out.isSome
-- Each point writes identical mode words to plain and crossing tokens.
-- Target modes are leaf (7), delayed mate (8), and in-leaf pair (11).
#guard (out.map fun s => ([316,328,318,330,347,359,349,361,380,392,382,394] : List ℕ).map
  (fun a => (s.mem (word 16 a)).val)) == some [5,5,7,7,4,4,8,8,5,5,11,11]
#guard (out.map fun s => ([616,628,618,630,647,659,649,661,680,692,682,694] : List ℕ).map
  (fun a => (s.mem (word 16 a)).val)) == some [3,3,2,2,5,5,4,4,9,9,8,8]
#guard (out.map fun s => ([53,54,55,60,61] : List Reg).map
  (fun a => (s.reg a).val)) == some [106,0,7,23,0]
#guard (out.map fun s => ([20,21,22,100,102,104,300,690,700] : List ℕ).map
  (fun a => (s.mem (word 16 a)).val)) == some [1,2,5,0,3,7,45321,45321,45321]
#print axioms Native.start

end WMI.Search.LeafCursor.Smoke

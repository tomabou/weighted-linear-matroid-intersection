import WMI.StepColumnRecode

namespace WMI.StepColumnRecodeSmoke
open WMI.RAM WMI.StepTranspose

def input : State 32 :=
  let s := State.start (fun _ => word 32 4242)
  -- Old P: [2, 0, 3, 1], new P: [1, 3, 0, 2], so relative [3,2,1,0].
  -- Three rows do not fill the last two-lane transpose tile.
  let xs : List (ℕ × ℕ) := [(2,1),(3,3),(4,0),(5,2),(700,1),(701,3),(702,0),(703,2),
    (87,1),(88,2),(89,2),(90,1),(91,0),(92,3),(93,3),(94,0),(95,2),(96,1),(97,0),(98,3),
    (86,12345),(99,4319),(100,3328),(101,815),(102,991),(103,9999),(600,3677)]
  let t := xs.foldl (fun s (a,v) => s.write (word 32 a) (word 32 v)) s
  let rr : List (Reg × ℕ) := [(64,87),(65,1100),(66,900),(67,1000),(68,1200),(69,2),(70,1),
    (71,2),(72,3),(73,4),(74,800),(75,810),(241,4),(243,2),(244,700),(245,800)]
  rr.foldl (fun s (r,v) => s.put r (word 32 v)) t

def code := compile (ColumnRecode.code 2)
def out := run code 3050 (word 32 0) input
#guard (run code 3049 (word 32 0) input).isNone
#guard out.isSome
#guard (out.map fun s => ([2,3,4,5,800,801,802,803,810,811] : List ℕ).map
  (fun a => (s.mem (word 32 a)).val)) == some [2,0,3,1,3,2,1,0,0,1]
#guard (out.map fun s => ((List.range 12).map (87+·)).map
  (fun a => (s.mem (word 32 a)).val%4)) == some [1,2,2,1,3,0,0,3,0,3,1,2]
#guard (out.map fun s => ([86,99,100,101,102,103,600,700,701,702,703] : List ℕ).map
  (fun a => (s.mem (word 32 a)).val)) == some [12345,4319,3328,815,991,9999,3677,1,3,0,2]
#print axioms ColumnRecode.exec

end WMI.StepColumnRecodeSmoke

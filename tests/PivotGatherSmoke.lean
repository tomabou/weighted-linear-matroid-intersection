import WMI.PivotGatherCost

open WMI.RAM WMI.PivotCache

namespace WMI.PivotGatherSmoke

def image : State 16 :=
  ([(205,1),(206,3),(207,2),(208,2),(209,1),
     (212,300),(213,2),(214,330),(215,10),
     (216,100),(217,8),(218,200),(219,10),(220,2),(221,2),(255,32)] : List (Reg × Nat)).foldl
    (fun s (z,x) => s.put z (word 16 x)) (State.start (fun z => z))

def stage (cols : Nat) (s : State 16) : Option (State 16) :=
  run (compile (.seq PanelHeader.code (GatherReady.code 2)))
    (12+GatherReady.ticks 2 2 2 cols+1) (word 16 0) s

def pass := stage 2 image
def again := pass.bind (fun s => stage 1 ((s.put 205 (word 16 0)).put 208 (word 16 1)))

def words (base width : Nat) (s : State 16) : List Nat :=
  (List.range width).map (fun i => (s.mem (word 16 (base+i))).val)

def regs (xs : List Reg) (s : State 16) : List Nat :=
  xs.map (fun r => (s.reg r).val)

#guard (pass.map (words 32 16)) ==
  some [100,101,102,103,108,109,110,111,202,203,204,205,212,213,214,215]
#guard (pass.map (regs [50,124,125,140,142,144,145,146,147,205,206,207,208,209])) ==
  some [8,0,4,302,10,2,2,330,1,1,3,2,2,1]
#guard (again.map (words 32 12)) ==
  some [100,101,102,103,108,109,110,111,200,201,210,211]
#guard (again.map (regs [50,124,125,140,142,144,145,146,147,216,217,218,219,220,221])) ==
  some [6,0,4,300,10,2,1,330,1,100,8,200,10,2,2]
#guard (again.map (words 200 8)) == some [200,201,202,203,204,205,206,207]

end WMI.PivotGatherSmoke

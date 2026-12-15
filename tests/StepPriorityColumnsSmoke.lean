import WMI.StepPriorityColumns

open WMI.RAM WMI.StepTranspose WMI.PivotCache
namespace WMI.PriorityColumnsSmoke

def raw : List Nat := [1,1,3,2,3,0,3,0,1,3,3,3]

def init : State 16 :=
  let s := State.start fun _ => word 16 777
  let t := raw.zipIdx.foldl (fun st (x,k) =>
    (st.write (word 16 (80+2*k)) (word 16 x)).write (word 16 (81+2*k)) (word 16 (x^^^3))) s
  let v := ([4,2,0,3,1] : List Nat).zipIdx.foldl
    (fun st (x,k) => st.write (word 16 (130+k)) (word 16 x)) t
  (v.put 198 (word 16 150)).put 199 (word 16 2)

def exe : Option (State 16) := do
  let s ← run (compile IndexCopy.iota) 16 (word 16 0) init
  let anchors : List (Reg × Nat) := [(64,80),(65,500),(66,200),(67,280),(68,420),(69,2),
    (70,1),(71,2),(72,3),(73,5),(74,130),(75,150)]
  let t := anchors.foldl (fun st (r,v) => st.put r (word 16 v)) s
  run (compile (PriorityColumns.command 2)) 4080 (word 16 0) t

def validRow (r plane : Nat) (s : State 16) :=
  (List.range 5).map fun c => (s.mem (word 16 (500+r*6+(c/2)*2+plane))).val.testBit (c%2)

#guard exe.map (validRow 0 0) == some [true,true,true,false,false]
#guard exe.map (validRow 1 0) == some [false,true,false,true,true]
#guard exe.map (validRow 2 0) == some [true,false,true,false,true]
#guard exe.map (validRow 0 1) == some [false,false,false,true,true]
#guard exe.map (validRow 1 1) == some [true,false,true,false,false]
#guard exe.map (validRow 2 1) == some [false,true,false,true,false]
#guard exe.map (fun s => ([130,131,132,133,134,150,151,419,422,524] : List Nat).map
  fun a => (s.mem (word 16 a)).val) == some [4,2,0,3,1,0,1,777,777,777]

#print axioms PriorityColumns.compiled

end WMI.PriorityColumnsSmoke

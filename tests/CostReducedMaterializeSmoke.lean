import WMI.CostReducedMaterialize

open WMI.RAM WMI.Cost.WideOuter.Reduced
namespace WMI.Tests.CostReducedMaterialize
def input (k : Nat) : State 12 :=
  let base := State.start (fun _ => word 12 777)
  let data := ([(0,2),(1,16),(98,91),(99,92),(400,k),(401,9),(402,3),
    (500,17),(501,4),(502,5),(503,6),(504,7),(505,25),(506,8),(507,9),(508,10),(509,11)] :
    List (Nat × Nat)).foldl (fun s (a,v) => s.write (word 12 a) (word 12 v)) base
  ([(190,9),(191,400),(192,500),(210,2)] : List (Reg × Nat)).foldl
    (fun s (r,v) => s.put r (word 12 v)) data

def probe (k fuel : Nat) : Option (List Nat × List Nat) := do
  let t ← run (compile materialize) fuel (word 12 0) (input k)
  let m := fun a => (t.mem (word 12 a)).val
  return ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,98,99,401,402,500,509].map m,
    [190,191,192,210].map fun r => (t.reg r).val)

#guard probe 2 157 == some ([2,2,777,777,4,8,6,10,5,9,7,11,17,25,91,92,777,91,92,9,3,17,11],
  [9,400,500,2])
#guard (probe 2 156).isNone
#guard probe 0 87 == some ([2,0,91,92,777,777,777,777,777,777,777,777,777,777,777,777,777,91,92,9,3,17,11],
  [9,400,500,2])
#print axioms WMI.Cost.WideOuter.Reduced.material_exec
end WMI.Tests.CostReducedMaterialize

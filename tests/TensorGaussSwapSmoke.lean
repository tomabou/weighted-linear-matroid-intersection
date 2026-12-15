import WMI.TensorGaussSwapImage

open WMI.RAM WMI.TensorPrune
namespace WMI.TensorGaussSwapSmoke

def initial (a c w : Nat) : State 16 :=
  let m := State.start fun _ => word 16 777
  let s := ([1,2,3,4] : List Nat).zipIdx.foldl
    (fun s (x,j) => s.write (word 16 (80+j)) (word 16 x)) m
  let t := ([9,8,7,6] : List Nat).zipIdx.foldl
    (fun s (x,j) => s.write (word 16 (100+j)) (word 16 x)) s
  ([(151,a),(152,c),(153,w),(171,444),(172,445),(220,902),(237,999)] :
    List (Reg × Nat)).foldl (fun s (r,x) => s.put r (word 16 x)) t

def runCase (a c w : Nat) :=
  run (compile GaussSwap.code) (GaussSwap.ticks a c w+1) (word 16 0) (initial a c w)

def mem (ns : List Nat) (s : State 16) := ns.map fun a => (s.mem (word 16 a)).val
def regs (rs : List Reg) (s : State 16) := rs.map fun r => (s.reg r).val

#guard (runCase 80 100 4).map (mem [79,80,81,82,83,84,99,100,101,102,103,104]) ==
  some [777,9,8,7,6,777,777,1,2,3,4,777]
#guard (runCase 100 80 4).map (mem [80,81,82,83,100,101,102,103]) == some [9,8,7,6,1,2,3,4]
#guard (runCase 80 80 4).map (mem [80,81,82,83,100,101,102,103]) == some [1,2,3,4,9,8,7,6]
#guard (runCase 80 100 0).map (mem [80,81,82,83,100,101,102,103]) == some [1,2,3,4,9,8,7,6]
#guard (runCase 80 100 4).map (regs [151,152,153,171,172,220,237]) == some [80,100,4,444,445,902,999]

#print axioms GaussSwap.compiled
#print axioms GaussSwap.exec_image
#print axioms GaussSwap.Image.cells

end WMI.TensorGaussSwapSmoke

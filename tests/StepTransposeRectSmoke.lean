import WMI.StepTransposeCold

open WMI.RAM WMI.StepTranspose
namespace WMI.StepTransposeRectSmoke

-- 3×5 live bits, L=2 gives a physical 4×6. One of two interleaved
-- planes is selected; its padding is deliberately nonzero.
def packets : List Nat := [1,1,3,2,3,0,3,0,1,3,3,3]
def init : State 16 :=
  let s := State.start fun _ => word 16 777
  let t := packets.zipIdx.foldl (fun st (x,k) => st.write (word 16 (80+2*k)) (word 16 x)) s
  ([(10,80),(11,200),(12,350),(13,2),(14,3),(15,5),(16,2),(17,1),(255,123)] :
    List (Reg × Nat)).foldl (fun st (r,x) => st.put r (word 16 x)) t

def out : List Nat := (List.range 12).map fun k => 200+2*k
def mem (addresses : List Nat) (s : State 16) := addresses.map fun a => (s.mem (word 16 a)).val
def exe := run (compile Rect.cold) 929 (word 16 0) init

#guard exe.map (mem out) == some [1,3,2,3,3,2,2,2,1,3,1,2]
#guard exe.map (mem [79,80,81,82,83,102,103,199,201,203,207,211,223,224,349,352]) ==
  some [777,1,777,1,777,3,777,777,777,777,777,777,777,777,777,777]

#print axioms Rect.cold_exec

end WMI.StepTransposeRectSmoke

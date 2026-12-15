import WMI.StepTransposeBound

open WMI.RAM WMI.StepTranspose
namespace WMI.StepTransposeSmoke

-- Four active bits, one plane selected from interleaved rows. The extra
-- words in the strides contain sentinel values rather than zero padding.
def rows : List Nat := [1,2,7,9]
def args : List (Reg × Nat) := [(32,77),(33,200),(34,350),(35,5),(36,6),
  (37,4),(38,2),(40,77),(41,5),(42,4),(43,2),(255,123)]
def init : State 16 :=
  let s := State.start fun _ => word 16 777
  let v := rows.zipIdx.foldl (fun st (x,i) => st.write (word 16 (77+i*5)) (word 16 x)) s
  args.foldl (fun st (r,x) => st.put r (word 16 x)) v

def view (addresses : List Nat) (s : State 16) :=
  addresses.map fun p => (s.mem (word 16 p)).val

-- Execute actual fixed bytecode at its exact halt time, not the cost bound.
#guard (run (compile tile) 203 (word 16 0) init).map (view [77,82,87,92,78,91,200]) ==
  some [13,6,4,8,777,777,777]
#guard (run (compile Transfer.code) 351 (word 16 0) init).map
  (view [200,206,212,218,77,82,87,92,199,201,217,219,349,354]) ==
  some [13,6,4,8,1,2,7,9,777,777,777,777,777,777]

#print axioms compiled_tile
#print axioms Transfer.exec
#print axioms Transfer.grid_charge

end WMI.StepTransposeSmoke

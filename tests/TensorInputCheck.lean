import WMI.TensorInput
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.TensorPrune

namespace WMI.TensorInputCheck

def enc := (ZMod.finEquiv 2).toEquiv.symm.trans (Equiv.swap 0 1)
def g : Input.Geometry := ⟨100,170,200,300,400,2⟩

def input : State 16 :=
  let init : State 16 := State.start fun a => a
  let data := ([1,0,1,1,0,0,1,1,0,1,0,1,1,1,0,1,0,0,1,1] : List Nat).zipIdx
  let perm := ([3,0,4,1,2] : List Nat).zipIdx
  let a := data.foldl (fun s (v,j) => s.write (word 16 (100+j)) (word 16 (1-v))) init
  let b := perm.foldl (fun s (v,j) => s.write (word 16 (170+j)) (word 16 v)) a
  ([(230,100),(231,170),(232,200),(233,300),(234,400),(235,5),(236,2),(237,2),(238,3)] :
    List (Reg × Nat)).foldl (fun s (r,v) => s.put r (word 16 v)) b

def result := run (compile (Input.code enc)) (Input.bill enc g 2 5) (word 16 0) input

def words (base size : Nat) (s : State 16) :=
  (List.range size).map fun i => (s.mem (word 16 (base+i))).val

#guard (result.map (words 400 24)) ==
  some [1,2,0,3,1,0,3,0,0,3,0,1,0,3,2,1,1,0,0,3,1,2,0,1]
#guard (result.map (words 100 20)) == some (words 100 20 input)
#guard (result.map (words 170 5)) == some [3,0,4,1,2]
#guard (result.map (words 399 1)) == some [399]
#guard (result.map (words 424 1)) == some [424]

end WMI.TensorInputCheck

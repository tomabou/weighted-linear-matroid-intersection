import WMI.TensorTable
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.TensorPrune

namespace WMI.TensorGridCheck

def enc := (ZMod.finEquiv 2).toEquiv.symm.trans (Equiv.swap 0 1)

def image : State 16 :=
  let init : State 16 := State.start fun a => a
  let A := ([5,10,11,4,6,9,12,3] : List Nat).zipIdx
  let B := ([3,12,13,2,10,5,14,1] : List Nat).zipIdx
  let a := A.foldl (fun s (v,j) => s.write (word 16 (100+j)) (word 16 v)) init
  let b := B.foldl (fun s (v,j) => s.write (word 16 (200+j)) (word 16 v)) a
  ([(190,100),(191,200),(193,400),(181,4),(182,2),(192,2),(194,2),(195,1)] :
    List (Reg × Nat)).foldl (fun s (r,v) => s.put r (word 16 v)) b

def result := run (compile (Table.grid enc)) (Table.gridBill enc 2 2 2 + 1) (word 16 0) image

def words (base size : Nat) (s : State 16) :=
  (List.range size).map fun i => (s.mem (word 16 (base+i))).val

#guard (result.map (words 400 16)) ==
  some [1,14,9,6,0,15,10,5,2,13,12,3,2,13,12,3]
#guard (result.map (words 100 8)) == some [5,10,11,4,6,9,12,3]
#guard (result.map (words 200 8)) == some [3,12,13,2,10,5,14,1]
#guard (result.map (words 399 1)) == some [399]
#guard (result.map (words 416 1)) == some [416]

end WMI.TensorGridCheck

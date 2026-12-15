import WMI.TensorElimCommitBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

open WMI.RAM WMI.TensorPrune WMI.PivotCache

namespace WMI.TensorCommitSmoke
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def e5 := (ZMod.finEquiv 5).toEquiv.symm.trans (Equiv.swap 0 4)

def init (values : List Nat) : State 16 :=
  let s := State.start fun _ => word 16 777
  let banks : List (Nat × Nat) :=
    (values.zipIdx.map fun (a,k) => (100+k,a)) ++
      [(650,1),(651,4),(652,2),(653,4),(700,0),(800,222)]
  let t := banks.foldl (fun s (a,x) => s.write (word 16 a) (word 16 x)) s
  let args : List (Reg × Nat) := [(95,300),(174,FieldInit.times 5 300),(181,100),(182,654),
    (183,701),(184,0),(185,4),(188,FieldInit.inverse 5 300),(255,412)]
  args.foldl (fun s (z,v) => s.put z (word 16 v)) t

def executeCase (values : List Nat) (fuel : Nat) : Option (State 16) := do
  let s ← run (compile (FieldInit.code e5)) (4*FieldInit.span 5+1) (word 16 0) (init values)
  run (compile (ElimCommit.appendProgram e5)) fuel (word 16 0) s

def mem (addresses : List Nat) (s : State 16) :=
  addresses.map fun a => (s.mem (word 16 a)).val

def regs (ids : List Reg) (s : State 16) := ids.map fun z => (s.reg z).val

-- Encoded zero is 4, not 0. Residual [0,0,3,4] must use pivot column 2.
-- Its normalized row is [0,0,1,3] since 3⁻¹=2 in F_5.
#guard (executeCase [4,4,3,0] 93).map (mem [654,655,656,657,701]) == some [4,4,1,3,2]
#guard (executeCase [4,4,3,0] 93).map (regs [74,72,181,182,183,185,188,255]) ==
  some [1,2,100,654,701,4,375,412]
#guard (executeCase [4,4,3,0] 93).map (mem [100,101,102,103,650,651,652,653,700,800]) ==
  some [4,4,3,0,1,4,2,4,0,222]

-- An exact zero residual writes neither inactive row nor inactive index.
#guard (executeCase [4,4,4,4] 52).map (mem [654,655,656,657,701]) == some [777,777,777,777,777]
#guard (executeCase [4,4,4,4] 52).map (regs [74,72]) == some [0,4]

-- Also execute the preceding charged elimination sweep, not a precomputed
-- residual. The old pivot row [1,0,2,0] clears the first coordinate.
def runSweepAppend : Option (State 16) := do
  let boot := ([(175,FieldInit.minus 5 300),(176,5),(182,650),(183,700),(184,1),(186,1)] :
    List (Reg × Nat)).foldl (fun s (z,v) => s.put z (word 16 v)) (init [2,4,2,0])
  let s ← run (compile (FieldInit.code e5)) (4*FieldInit.span 5+1) (word 16 0) boot
  let cmd := Cmd.seq ElimSweep.command (ElimCommit.appendProgram e5)
  run (compile cmd) (ElimSweep.ticks 4 1+93) (word 16 0) s

#guard runSweepAppend.map (mem [100,101,102,103,650,651,652,653,654,655,656,657,700,701]) ==
  some [4,4,3,0,1,4,2,4,4,4,1,3,0,2]

#print axioms ElimCommit.compiled
#print axioms ElimCommit.append_from_sweep

end WMI.TensorCommitSmoke

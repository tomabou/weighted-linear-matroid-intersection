import WMI.TensorSchurOperands
import WMI.TensorSchurCut
import Mathlib.Algebra.Field.ZMod

/-! Native packed Schur operand preparation, not the subsequent multiply.
The group starts at packet 1 and crosses into a partial final packet.
The actually read minor-row tape is [2,0], not a contiguous prefix.
Field zero is code 4, and every invalid source lane is dirty in all
five bitplanes. The only valid tail output is one-hot encoded zero. -/
namespace WMI.TensorSchurOperandsSmoke
open WMI.RAM WMI.Packed WMI.TensorPrune WMI.Cost.ProfileDriver
open WMI.Cost.ProfileDriver.Groups

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def e := (ZMod.finEquiv 5).toEquiv.symm.trans (Equiv.swap 0 4)
def g : Layout := ⟨100,110,7,3,4,10,15,3⟩
def source : ℕ := 24
def work : ℕ := 128
def rows : ℕ := 3
def selected : ℕ := 2
def capacity : ℕ := 2
def startPacket : ℕ := 1
def groupWidth : ℕ := 2
def validLaneCount : ℕ := 2
def coefficientSlab := SchurCoeffBridge.targetAt 5 work rows selected
def rowTape := GatherSetup.outputAt work rows selected
def scratch := ABI.suffix 5 work rows selected
def bank := ABI.bankAt 5 work rows selected capacity
def rhs := ABI.rightAt 5 work rows selected capacity

def scalarCodes : List ℕ := [1,4,2,3,0,1]

def srcCode (row col : ℕ) : ℕ := (e ((3*row+col : ℕ) : ZMod 5)).val
def plane (row packet z : ℕ) : ℕ :=
  -- Also dirty one high lane outside g.lanes so comparisons below read
  -- only the ABI's active lanes for B.
  256 + ((List.range g.lanes).map fun lane =>
    if let c := packet*g.lanes+lane; c≥g.columns ∨ srcCode row c=z then 2^lane else 0).sum

def writeWords (s : State 16) (p : ℕ) (xs : List ℕ) : State 16 :=
  xs.zipIdx.foldl (fun t (x,i) => t.write (word 16 (p+i)) (word 16 x)) s

def input : State 16 :=
  let s := State.start (fun _ => word 16 42705)
  let packed := (List.range rows).flatMap fun i =>
    (List.range g.packets).flatMap fun j =>
      (List.range 5).map fun z => plane i j z
  let t := writeWords (writeWords (writeWords s source packed) rowTape [2,0]) coefficientSlab scalarCodes
  let seeded := (List.range 256).foldl (fun a r => a.put (word 8 r) (word 16 (1000+r))) t
  ([(163,selected),(173,work),(174,source),(176,rows),(177,rowWords g 5),
    (180,startPacket),(181,groupWidth),(182,validLaneCount),(183,2),(184,capacity),(185,g.packets),
    (186,Groups.lastLanes g),(187,g.lanes),(189,1),
    (230,g.metadata),(231,g.tapes),(232,g.slots),(233,g.packets),(234,g.lanes),
    (235,g.columns),(236,g.mask),(237,g.half)] : List (Reg × ℕ)).foldl
    (fun a (r,v) => a.put r (word 16 v)) seeded

def program := compile (ABI.lower e)
def fuel := ABI.lowerTicks 5 rows selected groupWidth+1
def out := run program fuel (word 16 0) input

def words (s : State 16) (p count : ℕ) : List ℕ :=
  (List.range count).map fun i => (s.mem (word 16 (p+i))).val

def registers (s : State 16) (rs : List Reg) : List ℕ := rs.map fun r => (s.reg r).val

def pins : List Reg := [171,172] ++ (List.range 11).map (fun i => word 8 (180+i))

theorem cut : SchurTile.Cut g startPacket groupWidth validLaneCount g.lanes := by
  have p : g.packets=Rows.parts g.columns g.lanes := by decide
  exact SchurCut.arithmetic (off:=startPacket) (rem:=2) (cap:=capacity)
    p (by decide) (by decide) (by decide) (by decide) (by decide)

theorem room : ABI.Geom 16 5 work rows selected capacity groupWidth 48 :=
  ABI.geom (by decide) (by decide) (by decide) (by decide) (by decide)

#guard fuel == 674
#guard out.isSome
#guard (run program (fuel-1) (word 16 0) input).isNone

-- The independent left oracle expands each scalar code to all 16 lanes.
#guard out.map (fun t => words t bank 30) ==
  some (scalarCodes.flatMap fun code => (List.range 5).map (fun z => if z=code then 65535 else 0))

-- Plane words for rows 2 and 0, packets 1 and 2. The masks are literal
-- expected live masks and verify every plane, not merely the zero plane.
#guard out.map (fun t => (words t rhs 20).map (· % 16)) ==
  some [0,2,4,8,1, 1,0,0,0,14, 1,4,8,0,2, 2,0,0,1,12]
#guard out.map (fun t => words t scratch 2) == some [0,1]

-- Actual multiplier Call.Args order: packed offset, alphabet-bank
-- wire index, scale, left wire offset, right wire offset, dimensions.
#guard out.map (fun t => registers t [255,50,120,124,125,127,128,129]) ==
  some [338,10,3,0,6,3,2,2]
#guard out.map (fun t => registers t pins) == some (registers input pins)
#guard out.map (fun t => registers t [230,231,232,233,234,235,236,237]) ==
  some (registers input [230,231,232,233,234,235,236,237])
#guard out.map (fun t => words t source 45) == some (words input source 45)
#guard out.map (fun t => words t rowTape 2) == some [2,0]
#guard out.map (fun t => words t coefficientSlab 6) == some scalarCodes
#guard out.map (fun t => words t (rhs+20) 2) == some [42705,42705]
#print axioms ABI.lower_exec
end WMI.TensorSchurOperandsSmoke

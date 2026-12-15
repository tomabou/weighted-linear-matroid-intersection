import WMI.PivotPatchSuccess

/-!
Instruction-level regression for sparse return editing + post-pivot promotion.
The synthetic tape exercises a returned left vertex, a two-quadruple path,
a retired singleton and a negative right price. It is a bytecode fixture,
not a claim that some particular solver input emitted the synthetic tape.
-/
namespace WMI.PivotCache.Rebase.Resume.Smoke
open WMI.RAM

def initial : State 12 :=
  let data : List (Nat × Nat) :=
    [(0,2),(1,3),
     (32+4,4094),(32+1,2),(32+5,1),
     (40,8),(41,1),(43,0),
     (48+4,19),(48+1,5),(48+5,4),
     (64,1),(64+1,3),(64+5,7),
     (80,30),(80+1,2),(80+5,8),
     (626,9),(627,800),(628,11)]
  let events := [3,1,7,1,3,6,5,0,4,0,6,4,3,4,5,2,4,2,6,5,11,5]
  let tape := events.zipIdx 800 |>.map (fun a => (a.2,a.1))
  ((data++tape).foldl (fun s (i,x) => s.write (word 12 i) (word 12 x))
    (State.start id)).put 141 (word 12 2)

def program := compile (success 4)
def result (fuel : Nat) := run program fuel (word 12 0) initial
def observe (s : State 12) :=
  ([141,170,226,230].map (fun z => (s.reg z).val),
    [36,37,40,41,43,52,53,64,65,80,81,31,88,625,626,627,628,800,821,833].map
      (fun z => (s.mem (word 12 z)).val))

-- Header 43; eleven-event edit 178; raw parser setup 4; raw parser 194;
-- two sparse updates 67; clock increment 2; halt 1.
#guard ((result 489).map observe) == some
  ([2,0,21,32],[4093,3,7,10,1,18,6,0,8,30,9,31,88,625,9,800,11,3,5,833])
#guard (result 488).isNone
#guard (result 490).isNone

end WMI.PivotCache.Rebase.Resume.Smoke

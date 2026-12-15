import WMI.CostWideLocated

/-! Regression for the physical hand-off. Both profile arrays exist in the
same dirty memory image. Changing only r191 selects which one is used.
The initial dummy objective is 2*((2+1)*(2*2*1+1))+1 = 31. -/
namespace WMI.Cost.WideOuter.Located.Smoke
open WMI.RAM

def data : State 16 :=
  ([(0,2),(1,3),(17,4),(18,6),(19,8),(20,31),(21,31),
    (40,0),(64,2),(65,2),(66,0)] : List (Nat × Nat)).foldl
    (fun s (i,x) => s.write (word 16 i) (word 16 x)) (State.start id)

def program := compile (.seq Gather.code (.seq init (block Counter.tick)))
def result (p fuel : Nat) :=
  run program fuel (word 16 0) ((data.put 191 (word 16 p)).put 192 (word 16 120))
def observe (s : State 16) :=
  ([190,191,192,210].map (fun z => (s.reg z).val),
    (List.range 10).map (fun z => (s.mem (word 16 (120+z))).val))

#guard ((result 64 121).map observe) ==
  some ([3,64,120,3],[8,7,13,10,16,4,5,11,8,14])
#guard ((result 40 49).map observe) ==
  some ([3,40,120,3],[120,121,122,123,124,125,126,127,128,129])
#guard (result 64 120).isNone
#guard (result 40 48).isNone

end WMI.Cost.WideOuter.Located.Smoke

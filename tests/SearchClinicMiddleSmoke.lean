import WMI.SearchClinicStroke
/-! Compiled full middle phase on synthetic classified buffers.
This fixture checks the register ABI from split tapes through all
dispatch headers, not a realizability claim about a particular matrix.
-/
namespace WMI.Search.Build.Band.Clinic.MiddleSmoke
open WMI.RAM

def input : State 24 :=
  let s := State.start (fun _ => word 24 45321)
  let vals : List (ℕ × ℕ) :=
    [(100,3),(101,0),(102,1),(103,2),(104,4),
     (105,1),(106,2),(107,3),(108,0),(109,4),
     (110,4),(111,1),(112,3),(113,0),(114,2),
     (120,1),(121,0),(122,2),(123,4),(124,3),
     (130,2),(140,0),(150,1),(151,1),(152,1),(153,0),(154,1),
     (1000,0),(1002,0),(1004,3),(1006,7),
     (1130,2),(1131,1),(1132,3),(1133,6),(1134,9),
     (1135,4),(1136,11),(1137,5),(1138,0),(1139,1),
     (1327,2),(1359,6),(1391,4),(1392,4)]
  let t := vals.foldl (fun u (a,v) => u.write (word 24 a) (word 24 v)) s
  let rr : List (Reg × ℕ) :=
    [(36,4000),(37,5000),(38,2),(39,4),(52,4),(90,1),(91,4),
     (135,8),(136,24),(137,2),(138,1),(139,100),(140,2000),(145,16),
     (155,180),(158,1000),(163,90000),(165,995),(170,1),(178,105),(179,120),
     (211,1),(212,4),(214,150),(220,1000),(222,1598),(223,311),
     (226,110),(227,130),(228,140),(239,2),(240,1),(241,300),(242,2),
     (243,400),(244,6),(245,450),(246,500),(247,550),(248,2),(249,600),(250,2)]
  rr.foldl (fun u (a,v) => u.put a (word 24 v)) t

def code := compile (middle 2 0)
def image (s : State 24) (a n : ℕ) := (List.range n).map (fun j => (s.mem (word 24 (a+j))).val)

def verified (s : State 24) : Bool :=
  -- The first five words are the inverse permutation reconstructed in RAM;
  -- the remaining words select current physical slots and their masks.
  image s 1470 21 == [3,1,4,2,0,0,2,4,3,1,0,1,1,1,0,2,1,0,2,4,3] &&
  image s 1495 4 == [5,5,4,1] && image s 1505 4 == [1,1,1,0] &&
  image s 1515 5 == [0,1,2,3,4] &&
  image s 1550 16 == [0,16777215,16777215,0,0,0,0,0,16777215,16777215,0,16777215,0,0,0,0] &&
  -- Duplicate cuts yield an empty child, even with poisoned scratch.
  image s 1909 9 == [83000,2014,0,4,80000,2117,0,4,82000] &&
  image s 2220 9 == [58000,2325,1,4,55000,2428,0,4,57000] &&
  image s 2531 9 == [33000,2636,2,4,30000,2739,1,4,32000] &&
  image s 2014 2 == [45321,45321] && image s 2117 2 == [45321,45321] &&
  image s 2325 2 == [29,0] && image s 2428 2 == [45321,45321] &&
  -- One retained hole in the high half, partial final packets on both sides.
  image s 2636 6 == [29,1,29,4,29,2] && image s 2739 2 == [30,2] &&
  image s 2694 5 == [1,45323,45320,45320,45322] &&
  image s 2703 3 == [1,45321,45321] && image s 2797 4 == [1,45321,45320,45321] &&
  -- The cut directory, numerical workspace and exposed archive pins survive.
  image s 1000 7 == [0,45321,0,45321,3,45321,7] &&
  image s 1469 1 == [45321] && image s 2842 1 == [45321] && image s 4000 1 == [45321] &&
  ([31,35,36,37,39,90,91,140,155,158,163,165,170,178,179] : List Reg).map
    (fun i => (s.reg i).val) == [0,4,4000,5000,4,1,4,2000,180,1000,90000,995,1,105,120]

#guard (run code 3660 (word 24 0) input).map verified == some true
#guard (run code 3659 (word 24 0) input).isNone
#print axioms execute_middle
#print axioms loaded_middle
end WMI.Search.Build.Band.Clinic.MiddleSmoke

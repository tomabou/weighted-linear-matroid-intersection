import WMI.SearchClinicStroke
/-!
Actual compiled per-separator callback on a deliberately nonzero memory.
The left visit has an unaligned start, three labels, one retired hole,
and a partial final packet. The right visit is repeated with zero width.
These synthetic buffers exercise the callback ABI, not a full problem.
-/
namespace WMI.Search.Build.Band.Clinic.Smoke
open WMI.RAM

def input : State 24 :=
  let s := State.start (fun _ => word 24 45321)
  let vals : List (ℕ × ℕ) :=
    [ (100,4),(101,1),(102,2),(103,0),
      (111,4),(112,5),(113,1),(120,3),(121,2),
      (131,1),(132,0),(133,2),(140,1),(141,0),
      (150,0),(151,1),(152,1),(165,1),(166,0),
      (171,2),(174,1),(175,0),(182,5),(183,6) ]
  let t := vals.foldl (fun u (a,v) => u.write (word 24 a) (word 24 v)) s
  let rr : List (Reg × ℕ) :=
    [(31,1),(32,1),(35,1),(40,0),(43,5000),(90,3),(91,5),
     (135,10),(136,24),(137,2),(138,1),(139,100),(140,2000),(145,16),
     (211,2),(212,5),(213,7),(214,160),(215,130),(216,150),(217,110),(218,120),
     (222,1000),(223,383),(228,140),(232,100),(233,102),(234,190),
     (235,210),(236,230),(237,170),(238,180),
     (239,2),(240,1),(241,300),(242,4),(243,400),(244,8),(245,450),
     (246,500),(247,550),(248,2),(249,600),(250,2)]
  rr.foldl (fun u (a,v) => u.put a (word 24 v)) t

def code := compile (inner 2 0)
def image (s : State 24) (a n : ℕ) := (List.range n).map (fun j => (s.mem (word 24 (a+j))).val)

def both := run code 1439 (word 24 0) input
def skipped := input.write (word 24 102) (word 24 0)
def one := run code 1076 (word 24 0) skipped

#guard (run code 1438 (word 24 0) input).isNone
#guard (run code 1075 (word 24 0) skipped).isNone
#guard (both.map fun s => image s 1383 9) == some [9000,1488,2,4,6000,1627,1,4,8000]
#guard (one.map fun s => image s 1383 9) == some [9000,1488,2,4,6000,1627,0,4,8000]

-- Live left and right numerical decks use different factors.
#guard (both.map fun s => image s 1424 16) ==
  some [2,1,5400,5300,5200,1,300,4,400,8,450,190,5700,0,0,0]
#guard (both.map fun s => image s 1472 16) ==
  some [1,0,7400,7300,7200,1,500,4,550,2,600,190,7700,2,1,7500]

-- The lanes hold (kind, permanent tag), and each active mask kills stale tail bits.
#guard (both.map fun s => image s 1488 6) == some [29,4,29,5,29,1]
#guard (both.map fun s => image s 1627 4) == some [30,3,30,2]
#guard (both.map fun s => image s 1550 3) == some [1,45321,45320]
#guard (both.map fun s => image s 1561 3) == some [1,45320,45321]
#guard (both.map fun s => image s 1689 4) == some [2,45322,45321,45323]

-- No out-of-lease writes or zero-width payload materialization.
#guard (both.map fun s => (image s 1382 1 ++ image s 1766 1)) == some [45321,45321]
#guard (one.map fun s => (image s 1627 4 ++ image s 1689 11)) == some (List.replicate 15 45321)
#guard (both.map fun s => ([31,32,35,40,43,90,91,222,223] : List Reg).map (fun i => (s.reg i).val)) ==
  some [1,1,1,0,5000,3,5,1000,383]
#print axioms stroke
end WMI.Search.Build.Band.Clinic.Smoke

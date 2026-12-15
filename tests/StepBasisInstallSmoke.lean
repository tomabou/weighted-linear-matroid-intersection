import WMI.StepBasisInstall

namespace WMI.StepBasisInstallSmoke
open WMI.RAM WMI.StepTranspose

def input : State 16 :=
  let s := State.start (fun _ => word 16 61234)
  -- Logical basis tags [6,5,2], normalized ranks [3,1,3].
  -- Descending rank within this side, ascending tag to break the tie
  -- gives old logical rows [2,0,1], not [0,2,1].
  let cells : List (ℕ × ℕ) := [(24,6),(25,5),(26,2),(149,3),(141,1),(117,3)]
  let t := cells.foldl (fun a (k,v) => a.write (word 16 k) (word 16 v)) s
  ([(10,400),(76,24),(78,3),(79,101),(80,15),(81,16),(85,4),
    (92,999),(178,700),(179,701),(190,555),(191,556),(192,557),(206,408),(207,412)] :
    List (Reg × ℕ)).foldl (fun a (k,v) => a.put k (word 16 v)) t

def code := compile BasisInstall.command
def out := run code 183 (word 16 0) input
#guard (run code 182 (word 16 0) input).isNone
#guard out.isSome
#guard (out.map fun s => [408,409,410,412,413,414].map
  (fun a => (s.mem (word 16 a)).val)) == some [2,0,1,1,2,0]
#guard (out.map fun s => [400,401,402].map
  (fun a => (s.mem (word 16 a)).val)) == some [778,792,917]
#guard (out.map fun s => [24,25,26,149,141,117,403,407,411,415].map
  (fun a => (s.mem (word 16 a)).val)) == some [6,5,2,3,1,3,61234,61234,61234,61234]
#guard (out.map fun s => ([92,178,179,190,191,192] : List Reg).map
  (fun r => (s.reg r).val)) == some [999,700,701,555,556,557]
#print axioms BasisInstall.exec
end WMI.StepBasisInstallSmoke

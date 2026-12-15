import WMI.SearchDualConfig

/-! # Exact physical splice of two disjoint oriented response banks -/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

variable {a' p' q' d' z w m : ℕ} {B : Nested.Dispatch.Panel b}

open WMI.Search.Nested.Dispatch
variable {shield : Reg → Prop} {origin : State b} {load left right : Cmd} {e : ℕ}
variable {A : Twin b} {us vs : Parts}

def weave := Cmd.seq (block config) Dual.code

theorem combine (tape : Tape s p A.addr ys)
    (table : Lanes.Written s A.addr (A.header d))
    (H : Deck A.fst.slots s A.fst.table A.fst.lanes d us)
    (K : Deck A.snd.slots s A.snd.table A.snd.lanes d vs)
    (U : Ready f false A.fst.slots [] ys us)
    (V : Ready f true A.snd.slots [] ys vs)
    (width : 30 < 2^b) (src : p+2*ys.length ≤ d)
    (room : d+2*(ys.length+bits us+bits vs) ≤ e) (fit : e < 2^b) :
    let ts := firstRows f.dag.columns f.dag.support [] ys
    ∃ t cpu, Exec weave s cpu t ∧ cpu ≤ 24*ys.length+Splice.fee us+Splice.fee vs+24 ∧
      Done s t d ts ∧ (t.reg 80).val=ts.length ∧
      ∀ r : Reg, 87 ≤ r.val → t.reg r=s.reg r := by
  intro ts
  obtain ⟨rd,ct,dst,lc,rc⟩ := configured tape table
  have size := length_limit U V
  have h : Args f (execute config s) p d (Splice.fee us) (Splice.fee vs) ys :=
    ⟨rd,ct,dst,width,tape.paired,
      ⟨_,_,_,_,lc,H.frame le_rfl H.fit (fun _ _ => rfl),U,rfl⟩,
      ⟨_,_,_,_,rc,K.frame le_rfl K.fit (fun _ _ => rfl),V,rfl⟩,
      written_same (s:=s) rfl tape.data,src,by omega⟩
  obtain ⟨t,cpu,go,le,done,len⟩ := exec h
  refine ⟨_,_,.seq (block_exec _ _) go,?_,done_pre (t:=execute config s) rfl done,
    len,fun r hr => (preserve go r hr).trans (config_regs _ _ hr)⟩
  change 21+cpu ≤ _
  omega

def mix (left right : Cmd) :=
  Cmd.seq (channel left) (.seq (channel right) weave)

def Twin.time (A : Twin b) (ys : List Packet) :=
  Dual.time A.fst false ys + Dual.time A.snd true ys + 24*ys.length +
    mergeTime A.fst false ys + mergeTime A.snd true ys + 24

structure Route (left right : Cmd) (shield : Reg → Prop) (origin : State b) (h : ℕ)
    (A : Twin b) (p a d e : ℕ) (f : Frozen) (ys : List Packet) : Prop where
  table : Lanes.Written origin A.addr (A.header d)
  addr : A.addr+9 ≤ h
  leftLoad : Load left shield origin h A.fst p A.addr a A.cut f false ys
  rightLoad : Load right shield origin h A.snd p A.addr A.cut d f true ys
  before : h ≤ a
  leftMask : a ≤ A.fst.mask
  rightMask : A.cut ≤ A.snd.mask
  width : 30 < 2^b
  src : p+2*ys.length ≤ a
  first : a ≤ A.cut
  last : A.cut ≤ d
  room : d+2*(ys.length+A.fst.slots.k*b+A.snd.slots.k*b) ≤ e
  fit : e < 2^b

theorem run_mix (route : Route left right shield origin h A p a d e f ys)
    (ctrl : Zone shield h a origin s) (tape : Tape s p A.addr ys) :
    let ts := firstRows f.dag.columns f.dag.support [] ys
    ∃ t cpu, Exec (mix left right) s cpu t ∧ cpu ≤ A.time ys ∧
      Kept s t ∧ Zone shield a e s t ∧ Lanes.Written t d (words tag ts) ∧
      (t.reg 80).val=ts.length := by
  intro ts
  obtain ⟨l,j,us,cpuL,hj,pL,zL,tL,deckL,okL,costL,bitsL⟩ :=
    one route.leftLoad route.leftMask route.src ctrl tape
  have start := route.first
  have stop := route.last
  have bounds := route.room
  have cap := route.fit
  have lo := route.before
  have hi := route.src
  have z := ctrl.seq zL lo start
  obtain ⟨r,k,vs,cpuR,hk,pR,zR,tR,deckR,okR,costR,bitsR⟩ :=
    one route.rightLoad route.rightMask (by omega) z tL
  have duo := zL.seq zR start stop
  have info := (z.seq zR (by omega) stop).old route.table
    (by change A.addr+9 ≤ h;exact route.addr) (by omega)
  obtain ⟨t,cpu,go,le,done,len,pT⟩ :=
    combine tR info (deckL.frame stop (by omega) (fun _ hz => zR.mem _ (.inl hz))) deckR
      okL okR route.width (by omega) (by omega) cap
  refine ⟨_,_,.seq cpuL (.seq cpuR go),?_,fun i hi lim =>
    (pT _ hi).trans ((pR i hi lim).trans (pL i hi lim)),⟨?_,?_⟩,done.1,len⟩
  · unfold Twin.time;omega
  · intro i hit
    have := length_limit okL okR
    exact (done.2 i (by omega)).trans (duo.mem _ (by omega))
  · exact fun i hi pass => (pT i (by omega)).trans (duo.keep i hi pass)

end WMI.Search.Dual

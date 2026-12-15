import WMI.SearchRouteLoop

/-! # Stable child projection by physical rank and serial positions -/
namespace WMI.Search.RouteRAM.Pull
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}

variable {rank : Node → ℕ} {cut : ℕ}


def init : List Op := [.lit 5 0,.lit 6 1,.lit 7 0,.lit 10 0]
def read : List Op :=
 [.load 8 0,.alu .add 0 0 6,.load 9 0,.alu .add 0 0 6,.alu .sub 1 1 6,
  .lit 11 12,.alu .lt 11 11 8]
def select : List Op :=
 [.lit 12 32,.alu .mul 12 12 9,.alu .add 12 2 12,.alu .add 12 12 8,.load 12 12,
  .alu .lt 11 12 3]
def record (k v : Reg) : List Op :=
 [.store 4 k,.alu .add 4 4 6,.store 4 v,.alu .add 4 4 6,.alu .add 5 5 6]
def send := Cmd.seq (block (record 10 7)) (block (record 8 9))
def choose := Cmd.seq (block select) (.branch 11 .skip send)
def body := Cmd.seq (block read) (.seq (.branch 11 choose .skip) (.op (.alu .add 7 7 6)))
def walk := Cmd.loop 1 body
def code := Cmd.seq (block init) (.seq walk (block (record 10 7)))

structure Ports (s : State b) (p n a cut d c i : ℕ) : Prop where
  input : s.reg 0=word b p
  left : s.reg 1=word b n
  table : s.reg 2=word b a
  splitAt : s.reg 3=word b cut
  dest : s.reg 4=word b d
  count : s.reg 5=word b c
  one : s.reg 6=word b 1
  index : s.reg 7=word b i
  zero : s.reg 10=word b 0

def Key (s : State b) (a d : ℕ) (rank : Node → ℕ) (x : Token) (v : Node) :=
  let addr := a+32*Parser.label v+(tag x).1
  addr < d ∧ (s.mem (word b addr)).val=rank v

def Item (s : State b) (a d : ℕ) (rank : Node → ℕ) : Token → Prop
  | .keep _ => True
  | .plain v => Key s a d rank (.plain v) v
  | .cross v => Key s a d rank (.cross v) v

structure Input (s : State b) (p n a cut d c i : ℕ)
    (rank : Node → ℕ) (xs : List Token) : Prop extends Ports s p n a cut d c i where
  keys : ∀ x ∈ xs, Item s a d rank x
  cutSmall : cut < 2^b
  width : 30 < 2^b
  fit : d < 2^b

structure Ready (s : State b) (p a cut d c i : ℕ) (rank : Node → ℕ) (xs : List Token) :
    Prop extends Input s p xs.length a cut d c i rank xs where
  tape : Lanes.Written s p (words tag xs)
  room : p+2*xs.length ≤ d

def Output (s t : State b) (d : ℕ) (ts : List Token) :=
  Lanes.Written t d (words tag ts) ∧ Parser.Frame s t d (2*ts.length)

variable {ts : List Token}

theorem Output.seq (x : Output s t d xs) (y : Output t u (d+2*xs.length) ts)
    (fit : d+2*xs.length < 2^b) : Output s u d (xs++ts) := by
  have cp := write_frame x.1 (by rwa [words_length]) (t:=u) (fun v _ hi =>
    y.2 v (.inl (by rwa [words_length] at hi)))
  rw [Output,List.length_append,words,List.flatMap_append]
  refine ⟨write_append (xs:=words tag xs) (ys:=words tag ts) cp ?_,?_⟩
  · rw [words_length];exact y.1
  · exact fun v hv => (y.2 v (by omega)).trans (x.2 v (by omega))

theorem Output.before (w : Output t u d xs) (mem : t.mem=s.mem) :
    Output s u d xs := ⟨w.1,fun z hz => (w.2 z hz).trans (congrFun mem _)⟩

theorem Output.after (w : Output s t d xs) (mem : u.mem=t.mem) :
    Output s u d xs := ⟨written_same mem w.1,fun z hz => (congrFun mem _).trans (w.2 z hz)⟩

theorem Ports.push (h : Ports s p n a cut d c i) (z v : Reg) (nv : v ≠ 4)
    (kind : s.reg z = word b (tag x).1) (key : s.reg v = word b (tag x).2)
    (room : d+2 < 2^b) :
    let u := execute (record z v) s
    Output s u d [x] ∧ Ports u p n a cut (d+2) (c+1) i := by
  intro u
  have mem : u.mem = ((s.write (word b d) (word b (tag x).1)).write
      (word b (d+1)) (word b (tag x).2)).mem := by
    change ((s.write (s.reg 4) (s.reg z)).write
      (Bin.eval .add (s.reg 4) (s.reg 6))
      (((s.write (s.reg 4) (s.reg z)).put 4 (Bin.eval .add (s.reg 4) (s.reg 6))).reg v)).mem = _
    rw [State.put_ne _ _ nv,State.write_reg]
    rw [h.dest,h.one,kind,key,Parser.add]
  obtain ⟨aa,vv,fr⟩ := Emit.stored mem room
  refine ⟨⟨⟨aa,vv,trivial⟩,fr⟩,
    ⟨h.input,h.left,h.table,h.splitAt,?_,?_,h.one,h.index,h.zero⟩⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 4) (s.reg 6)) (s.reg 6) = _
    rw [h.dest,h.one,Parser.add,Parser.add]
  · change Bin.eval .add (s.reg 5) (s.reg 6) = _
    rw [h.count,h.one,Parser.add]

theorem Ready.fetch (h : Ready s p a cut d c i rank (x::xs)) :
    let t := execute read s
    Ports t (p+2) xs.length a cut d c i ∧
      t.reg 8=word b (tag x).1 ∧ t.reg 9=word b (tag x).2 ∧
      t.reg 11=word b (if 12<(tag x).1 then 1 else 0) := by
  intro t
  have width := h.width
  have bound := (tags x).1
  have room := h.room
  have fit := h.fit
  rw [List.length_cons] at room
  have eq : t.reg 8=word b (tag x).1 := by
    change s.mem (s.reg 0)=_
    rw [h.input];exact h.tape.1
  refine ⟨⟨?_,?_,h.table,h.splitAt,h.dest,h.count,h.one,h.index,h.zero⟩,eq,?_,?_⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 0) (s.reg 6)) (s.reg 6) = _
    rw [h.input,h.one,Parser.add,Parser.add]
  · change Bin.eval .sub (s.reg 1) (s.reg 6) = _
    rw [h.left,h.one,List.length_cons,Parser.sub (by omega) (by omega),Nat.add_sub_cancel]
  · change s.mem (Bin.eval .add (s.reg 0) (s.reg 6)) = _
    rw [h.input,h.one,Parser.add];exact h.tape.2.1
  · change Bin.eval .lt (word b 12) (t.reg 8)=_
    rw [eq,Bin.eval,word_exact (by omega),word_exact (by omega)]

def front (rank : Node → ℕ) (cut i : ℕ) (x : Token) :=
  if active rank cut x then [.keep (.marker i),x] else [ ]

theorem node {v : Node}
    (h : Ready s p a cut d c i rank (x::xs)) (cell : Key s a d rank x v)
    (payload : (tag x).2=Parser.label v) (lt : 12<(tag x).1)
    (act : active rank cut x = decide (cut ≤ rank v))
    (room : d+2*(front rank cut i x).length < 2^b) :
    let es := front rank cut i x
    ∃ t k, Exec (.seq (block read) (.branch 11 choose .skip)) s k t ∧ k ≤ 26 ∧
      Output s t d es ∧ Ports t (p+2) xs.length a cut (d+2*es.length) (c+es.length) i := by
  obtain ⟨base,kind,name,go⟩ := h.fetch
  rw [ite_eq_left lt] at go
  have nz : word b 1 ≠ word b 0 := Emit.nz (by decide) (by have := h.width;omega)
  let u := execute select (execute read s)
  have ports : Ports u (p+2) xs.length a cut d c i :=
    ⟨base.input,base.left,base.table,base.splitAt,base.dest,base.count,base.one,base.index,base.zero⟩
  let y := execute read s
  have flag : u.reg 11 = word b (if rank v < cut then 1 else 0) := by
    change Bin.eval .lt (y.mem (Bin.eval .add (Bin.eval .add (y.reg 2)
      (Bin.eval .mul (word b 32) (y.reg 9))) (y.reg 8))) (y.reg 3) = _
    unfold y
    rw [kind,name,base.table,base.splitAt,payload,Atom.mul,Parser.add,Parser.add,
      Bin.eval,word_exact h.cutSmall]
    change word b (if (s.mem _).val < cut then 1 else 0)=_
    rw [cell.2]
  unfold front at room ⊢
  rw [act] at room ⊢
  by_cases hit : cut ≤ rank v
  · rw [ite_eq_left (decide_eq_true hit)] at room ⊢
    rw [ite_eq_right (Nat.not_lt_of_ge hit)] at flag
    obtain ⟨one,head⟩ := ports.push (x:=.keep (.marker i)) 10 7 (by decide) ports.zero ports.index
      (by change d+4 < 2^b at room;omega)
    obtain ⟨two,post⟩ := head.push (x:=x) 8 9 (by decide) kind name room
    exact ⟨_,_,.seq (block_exec _ _) (.yes (go ▸ nz) (.seq (block_exec _ _)
      (.no flag (.seq (block_exec _ _) (block_exec _ _))))),by decide,
      (one.seq two (by change d+4 < 2^b at room;change d+2 < 2^b;omega)).before rfl,post⟩
  · rw [ite_eq_right (mt of_decide_eq_true hit)]
    rw [ite_eq_left (Nat.lt_of_not_ge hit)] at flag
    exact ⟨_,_,.seq (block_exec _ _) (.yes (go ▸ nz)
      (.seq (block_exec _ _) (.yes (flag ▸ nz) .skip))),by decide,
      ⟨trivial,fun _ _ => rfl⟩,ports⟩

end WMI.Search.RouteRAM.Pull

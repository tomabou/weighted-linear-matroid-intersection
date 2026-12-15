import WMI.SearchRoutePlan

/-! # Two-cursor merge kernel. No nested list pointers or implicit moves. -/
namespace WMI.Search.RouteRAM
open WMI.RAM WMI.Search.Splice WMI.Search.Cross
variable {b i j k p q d n a r c : ℕ} {s t u : State b} {x : Token} {v : Node}
variable {xs : List Token} {y : Packet} {ys zs : List Packet} {rows : Bool} {caps : Budget}

def ask : List Op :=
  [.load 8 2,.alu .add 9 2 6,.load 9 9,.alu .lt 10 1 9]
def nextChild : List Op := [.alu .add 2 2 7,.alu .sub 3 3 6]
def nextParent : List Op := [.alu .add 0 0 7,.alu .add 1 1 6]
def put (tag : Reg) : List Op :=
  [.store 4 tag,.alu .add 4 4 6,.store 4 9,.alu .add 4 4 6,.alu .add 5 5 6]

/-- Parent cross tags [27,30] become plain [15,18] in a packet.
No other tags change. An inherited 7/8 denotes a source return. -/
def loadParent (rows : Bool) : List Op :=
  [.load 11 0,.alu .add 9 0 6,.load 9 9,.lit 8 20,
   .lit 12 24,.alu .lt 12 12 11,.lit 13 12,.alu .mul 12 13 12,.alu .sub 11 11 12,
   .lit 10 7,.alu .eq 10 11 10,.lit 12 8,.alu .eq 12 11 12,.alu .add 10 10 12,
   .lit 12 rows.toNat,.alu .mul 10 10 12]

def inheritOne (rows : Bool) :=
  Cmd.seq (block (loadParent rows)) <|
  .seq (.branch 10 (block (put 8)) .skip) (.seq (block (put 11)) (block nextParent))
def copyOne := Cmd.seq (block (put 8)) (block nextChild)
def skipOne := Cmd.seq (block nextParent) (block nextChild)
def choose (rows : Bool) := Cmd.branch 8 copyOne (.branch 10 (inheritOne rows) skipOne)
def step (rows : Bool) := Cmd.seq (block ask) (choose rows)
def loop (rows : Bool) := Cmd.loop 3 (step rows)
def init : List Op := [.lit 1 0,.lit 5 0,.lit 6 1,.lit 7 2]
def code (rows : Bool) := Cmd.seq (block init) (loop rows)

structure Ports (s : State b) (p i q n d c : ℕ) : Prop where
  parent : s.reg 0 = word b p
  index : s.reg 1 = word b i
  child : s.reg 2 = word b q
  count : s.reg 3 = word b n
  dest : s.reg 4 = word b d
  written : s.reg 5 = word b c
  one : s.reg 6 = word b 1
  two : s.reg 7 = word b 2

structure Ready (s : State b) (p i q d c : ℕ) (xs : List Token) (ys : List Packet) : Prop
    extends Ports s p i q ys.length d c where
  parents : Lanes.Written s p (words tag xs)
  children : Lanes.Written s q (words request ys)
  old : p+2*xs.length ≤ d
  new : q+2*ys.length ≤ d
  offsets : i+xs.length < 2^b
  width : 30 < 2^b
  fit : d < 2^b

def Written (s t : State b) (d : ℕ) (ys : List Packet) :=
  Lanes.Written t d (words request ys) ∧ Parser.Frame s t d (2*ys.length)

theorem Written.seq (x : Written s t d ys) (y : Written t u (d+2*ys.length) zs)
    (fit : d+2*ys.length < 2^b) : Written s u d (ys++zs) := by
  have cp := write_frame x.1 (by rwa [words_length]) (t:=u) (fun v _ hi =>
    y.2 v (.inl (by rwa [words_length] at hi)))
  rw [Written,List.length_append,words,List.flatMap_append]
  refine ⟨write_append (xs:=words request ys) (ys:=words request zs) cp ?_,?_⟩
  · rw [words_length];exact y.1
  · exact fun v hv => (y.2 v (by omega)).trans (x.2 v (by omega))

theorem Written.before (w : Written t u d ys) (mem : t.mem=s.mem) :
    Written s u d ys := ⟨w.1,fun z hz => (w.2 z hz).trans (congrFun mem _)⟩

theorem Written.after (w : Written s t d ys) (mem : u.mem=t.mem) :
    Written s u d ys := ⟨written_same mem w.1,fun z hz => (congrFun mem _).trans (w.2 z hz)⟩

theorem Ports.push (z : Reg) (h : Ports s p i q n d c)
    (kind : s.reg z = word b (request y).1) (key : s.reg 9 = word b (request y).2)
    (room : d+2 < 2^b) :
    let u := execute (put z) s
    Written s u d [y] ∧ Ports u p i q n (d+2) (c+1) := by
  intro u
  have mem : u.mem = ((s.write (word b d) (word b (request y).1)).write
      (word b (d+1)) (word b (request y).2)).mem := by
    change ((s.write (s.reg 4) (s.reg z)).write
      (Bin.eval .add (s.reg 4) (s.reg 6)) (s.reg 9)).mem = _
    rw [h.dest,h.one,kind,key,Parser.add]
  obtain ⟨a,v,fr⟩ := Emit.stored mem room
  refine ⟨⟨⟨a,v,trivial⟩,fr⟩,
    ⟨h.parent,h.index,h.child,h.count,?_,?_,h.one,h.two⟩⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 4) (s.reg 6)) (s.reg 6) = _
    rw [h.dest,h.one,Parser.add,Parser.add]
  · change Bin.eval .add (s.reg 5) (s.reg 6) = _
    rw [h.written,h.one,Parser.add]

theorem Ports.bump (h : Ports s p i q n d c) :
    Ports (execute nextParent s) (p+2) (i+1) q n d c := by
  refine ⟨?_,?_,h.child,h.count,h.dest,h.written,h.one,h.two⟩
  · change Bin.eval .add (s.reg 0) (s.reg 7) = _
    rw [h.parent,h.two,Parser.add]
  · change Bin.eval .add (s.reg 1) (s.reg 6) = _
    rw [h.index,h.one,Parser.add]

theorem Ports.consume (h : Ports s p i q (n+1) d c) (fit : n+1 < 2^b) :
    Ports (execute nextChild s) p i (q+2) n d c := by
  refine ⟨h.parent,h.index,?_,?_,h.dest,h.written,h.one,h.two⟩
  · change Bin.eval .add (s.reg 2) (s.reg 7) = _
    rw [h.child,h.two,Parser.add]
  · change Bin.eval .sub (s.reg 3) (s.reg 6) = _
    rw [h.count,h.one,Parser.sub (by omega) fit,Nat.add_sub_cancel]

theorem Ready.probe (h : Ready s p i q d c xs (y::ys)) :
    let u := execute ask s
    Ready u p i q d c xs (y::ys) ∧ u.mem=s.mem ∧
      u.reg 8=word b (request y).1 ∧ u.reg 9=word b (request y).2 ∧
      u.reg 10=Bin.eval .lt (word b i) (word b (request y).2) := by
  intro u
  have read : u.reg 9=word b (request y).2 := by
    change s.mem (Bin.eval .add (s.reg 2) (s.reg 6)) = _
    rw [h.child,h.one,Parser.add];exact h.children.2.1
  refine ⟨⟨⟨h.parent,h.index,h.child,h.count,h.dest,h.written,h.one,h.two⟩,
    written_same (s:=s) rfl h.parents,written_same (s:=s) rfl h.children,h.old,h.new,h.offsets,
    h.width,h.fit⟩,rfl,?_,read,?_⟩
  · change s.mem (s.reg 2) = _
    rw [h.child];exact h.children.1
  · change Bin.eval .lt (s.reg 1) (u.reg 9) = _
    rw [h.index,read]

end WMI.Search.RouteRAM

import WMI.SearchSpliceOrder

/-! # Flat ABI and fixed control for the lower-stream assembler -/
namespace WMI.Search.Splice
open WMI.RAM WMI.Search.Cross

variable {b k n L j i p a u d v q : ℕ} {s t y : State b} {xs ys : List ℕ} {rs : Parts}
variable {C : Slots b} {src out ptr count tableBase limit : ℕ}
variable {packets : List Packet} {tokens : List Token}

/-- Every record occupies two words. Event tags are in [0,11].
Plain seed tags use [15,18], row tag 20, crossing tags [27,30]. -/
def tag : Token → ℕ × ℕ
  | .keep e => (Parser.kind e,Parser.payload e)
  | .plain v => (12+Emit.knd v,Parser.label v)
  | .cross v => (24+Emit.knd v,Parser.label v)

def request : Packet → ℕ × ℕ
  | .frame e => tag (.keep e)
  | .seed v => tag (.plain v)
  | .row v => (20,Parser.label v)

def words {α} (f : α → ℕ × ℕ) (xs : List α) :=
  xs.flatMap fun x => [(f x).1,(f x).2]

theorem words_length {α} (f : α → ℕ × ℕ) (xs : List α) :
    (words f xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [words,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

def columns (C : Slots b) (s : State b) (tableBase : ℕ) :=
  ∀ x ∈ C.cols,
    s.mem (word b (tableBase+2*C.key x)) = word b (tag (.cross x)).1 ∧
    s.mem (word b (tableBase+2*C.key x+1)) = word b (tag (.cross x)).2

/-- Read registers 72..77: upper packet address/count, destination,
column table base, stripes per row, twice the lane width. r44 is the
lane-list base, set by the preceding filter. -/
def init : List Op := [.mov 78 44,.lit 79 1,.lit 80 0]
def push : List Op :=
  [.store 74 84,.alu .add 74 74 79,.store 74 85,.alu .add 74 74 79,.alu .add 80 80 79]
def loadLane : List Op :=
  [.load 86 78,.alu .add 78 78 79,.alu .add 86 86 86,.alu .add 86 81 86,
   .load 84 86,.alu .add 86 86 79,.load 85 86]
def emit := loadLane ++ push ++ [.alu .sub 83 83 79]
def lanes := Cmd.loop 83 (block emit)
def header : List Op := [.load 83 78,.alu .add 78 78 79]
def bump : List Op := [.alu .add 81 81 77,.alu .sub 82 82 79]
def stripe := Cmd.seq (block header) (.seq lanes (block bump))
def stripes := Cmd.loop 82 stripe
def setup : List Op := [.mov 81 75,.mov 82 76]
def expand := Cmd.seq (block setup) stripes
def ahead : List Op :=
  [.load 84 72,.alu .add 72 72 79,.load 85 72,.alu .add 72 72 79,.lit 86 20,
    .alu .eq 86 84 86,.alu .sub 73 73 79]
def next := Cmd.seq (block ahead) (.branch 86 expand (block push))
def scan := Cmd.loop 73 next
def code := Cmd.seq (block init) scan

structure Ports (C : Slots b) (s : State b) (tableBase src n out ptr count : ℕ) : Prop where
  upper : s.reg 72 = word b src
  left : s.reg 73 = word b n
  dest : s.reg 74 = word b out
  base : s.reg 75 = word b tableBase
  k : s.reg 76 = word b C.k
  width : s.reg 77 = word b (2*C.L)
  input : s.reg 78 = word b ptr
  one : s.reg 79 = word b 1
  written : s.reg 80 = word b count

structure Ready (C : Slots b) (s : State b) (tableBase src n out ptr count : ℕ)
    (xs : List ℕ) : Prop extends Ports C s tableBase src n out ptr count where
  data : Lanes.Written s ptr xs
  table : columns C s tableBase
  low : tableBase+2*(C.k*C.L) ≤ out
  gap : ptr+xs.length ≤ out
  fit : out < 2^b
  stripes : C.k < 2^b

def Done (s t : State b) (out : ℕ) (tokens : List Token) :=
  Lanes.Written t out (words tag tokens) ∧ Parser.Frame s t out (2*tokens.length)

theorem Done.join {more : List Token}
    (h : Done s t out tokens) (g : Done t y (out+2*tokens.length) more)
    (fit : out+2*tokens.length < 2^b) : Done s y out (tokens++more) := by
  rw [Done,List.length_append,words,List.flatMap_append]
  have old : Lanes.Written y out (words tag tokens) :=
    write_frame h.1 (by rwa [words_length]) (fun z _ hz => g.2 _ (.inl (by rwa [words_length] at hz)))
  refine ⟨write_append (xs:=words tag tokens) (ys:=words tag more) old ?_,?_⟩
  · rw [words_length];exact g.1
  · intro z hz
    exact (g.2 z (by omega)).trans (h.2 z (by omega))

theorem columns.keep (h : columns C s tableBase)
    (lo : tableBase + 2*(C.k*C.L) ≤ out) (fit : out < 2^b)
    (fr : ∀ z : Word b, z.val < out → t.mem z = s.mem z) : columns C t tableBase := by
  intro x hx
  have hk : C.key x < C.k*C.L := by
    have h := Nat.mul_le_mul_right C.L (show C.chunk x+1 ≤ C.k from C.limit x hx)
    rw [Nat.succ_mul] at h
    have := C.bounded x hx
    unfold Slots.key;omega
  rw [fr _ (by rw [word_exact (by omega)];omega),fr (word b (tableBase+2*C.key x+1))
    (by rw [word_exact (by omega)];omega)]
  exact h x hx

theorem Ready.push {tok : Token} (h : Ready C s tableBase src n out ptr count xs)
    (hi : out+2 < 2^b) (kind : s.reg 84 = word b (tag tok).1)
    (arg : s.reg 85 = word b (tag tok).2) :
    let t := execute Splice.push s
    Done s t out [tok] ∧ Ready C t tableBase src n (out+2) ptr (count+1) xs := by
  intro t
  have mem : t.mem = ((s.write (word b out) (word b (tag tok).1)).write
      (word b (out+1)) (word b (tag tok).2)).mem := by
    change ((s.write (s.reg 74) (s.reg 84)).write
      (Bin.eval .add (s.reg 74) (s.reg 79)) (s.reg 85)).mem = _
    rw [h.dest,h.one,kind,arg,Parser.add]
  obtain ⟨a,d,fr⟩ := Emit.stored mem hi
  have gap := h.gap
  have low := h.low
  refine ⟨⟨⟨a,d,trivial⟩,fr⟩,⟨⟨h.upper,h.left,?_,h.base,h.k,h.width,h.input,h.one,?_⟩,
    write_frame h.data (by omega) (fun z _ hz => fr z (.inl (by omega))),
    h.table.keep low h.fit (fun z hz => fr z (.inl hz)),by omega,by omega,hi,h.stripes⟩⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 74) (s.reg 79)) (s.reg 79) = _
    rw [h.dest,h.one,Parser.add,Parser.add]
  · change Bin.eval .add (s.reg 80) (s.reg 79) = _
    rw [h.written,h.one,Parser.add]

end WMI.Search.Splice

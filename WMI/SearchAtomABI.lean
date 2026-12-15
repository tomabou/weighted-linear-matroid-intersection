import WMI.SearchAtom

/-! # Shared mark arena and record-generation ABI for recursive atoms -/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

/-- Descriptors and input precede the mark arena. The output follows it.
r0,r1 are the read cursor and remaining count, r2,r3 the write cursor
and number written, r4,r5 the metadata and mark bases, r6 the unit,
r7 the label, r8..r13 scratch. -/
structure Job where
  n : ℕ
  a : ℕ
  z : ℕ

variable {J : Job}

def index (J : Job) (v : Node) := J.z+8*Parser.label v+Emit.knd v

theorem knd_small (v : Node) : Emit.knd v < 8 := by
  rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;> simp [Emit.knd]

theorem inside {v : Node} (h : Parser.label v < J.n) :
    J.z ≤ index J v ∧ index J v < J.z+8*J.n := by
  have := knd_small v
  unfold index
  omega

theorem inj {v u : Node} (h : index J v = index J u) : v = u := by
  have := knd_small v
  have := knd_small u
  unfold index at h
  have a : Emit.knd v = Emit.knd u := by omega
  have b : Parser.label v = Parser.label u := by omega
  rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;> rcases u with ⟨_|_,_⟩|⟨_|_,_⟩ <;>
    simp_all [Emit.knd,Parser.label]

def Marks (J : Job) (s : State b) (m : Seen) :=
  ∀ v, Parser.label v < J.n →
    (s.mem (word b (index J v)) = word b 0 ↔ v ∉ m)

structure Ports (J : Job) (s : State b) (p r d c : ℕ) : Prop where
  read : s.reg 0 = word b p
  left : s.reg 1 = word b r
  dest : s.reg 2 = word b d
  count : s.reg 3 = word b c
  base : s.reg 4 = word b J.a
  marks : s.reg 5 = word b J.z
  one : s.reg 6 = word b 1

structure Ready (J : Job) (s : State b) (p r d c : ℕ) (m : Seen) : Prop extends
    Ports J s p r d c where
  data : Marks J s m
  widthOK : 30 < 2^b
  gap : J.z+8*J.n ≤ d
  fit : d < 2^b

structure Live (J : Job) (s : State b) (p r d c g : ℕ) (m : Seen) : Prop extends
    Ready J s p r d c m where
  key : s.reg 7 = word b g

def Out (J : Job) (s t : State b) (d : ℕ) (xs : List Packet) :=
  Lanes.Written t d (words request xs) ∧
  ∀ u : Word b, (u.val < J.z ∨ J.z+8*J.n ≤ u.val) →
    (u.val < d ∨ d+2*xs.length ≤ u.val) → t.mem u=s.mem u

theorem Out.seq (x : Out J s t d xs) (v : Out J t y (d+2*xs.length) ys)
    (gap : J.z+8*J.n ≤ d) (fit : d+2*xs.length < 2^b) :
    Out J s y d (xs++ys) := by
  have copied : Lanes.Written y d (words request xs) :=
    write_frame x.1 (by rwa [words_length]) (fun u lo hi =>
      v.2 u (.inr (by omega)) (.inl (by rwa [words_length] at hi)))
  rw [Out,List.length_append,words,List.flatMap_append]
  refine ⟨write_append (xs:=words request xs) (ys:=words request ys) copied ?_,?_⟩
  · rw [words_length];exact v.1
  · intro u outside w
    exact (v.2 u outside (by omega)).trans (x.2 u outside (by omega))

theorem Out.prior (x : Out J s t d xs) (gap : J.z+8*J.n ≤ d)
    (u : Word b) (lo : u.val < J.z) : t.mem u=s.mem u :=
  x.2 u (.inl lo) (.inl (by omega))

theorem Out.before (x : Out J t y d xs)
    (f : ∀ u : Word b, (u.val < J.z ∨ J.z+8*J.n ≤ u.val) → t.mem u=s.mem u) :
    Out J s y d xs := ⟨x.1,fun u hu h => (x.2 u hu h).trans (f u hu)⟩

def emit : List Op :=
  [.store 2 8,.alu .add 2 2 6,.store 2 7,.alu .add 2 2 6,.alu .add 3 3 6]

def test (k : ℕ) : List Op :=
  [.lit 9 8,.alu .mul 9 9 7,.alu .add 9 5 9,.lit 10 k,.alu .add 9 9 10,.load 10 9]

def guard (k : ℕ) (body : Cmd) :=
  Cmd.seq (block (test k)) (.branch 10 .skip (.seq (.op (.store 9 6)) body))

def compileTree : Skeleton → Cmd
 | .nil => .skip
 | .emit x => block (.lit 8 (request x).1 :: emit)
 | .guard v p => guard (Emit.knd v) (compileTree p)
 | .seq p q => .seq (compileTree p) (compileTree q)

theorem independence (rows : Bool) (g : ℕ) (m : Mode) :
    compileTree (template rows g m) = compileTree (template rows 0 m) := by
  cases rows <;> rcases m with ⟨_|_,_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ | ⟨_|_⟩ <;> rfl

theorem Live.out {x : Packet} (h : Live J s p r d c g m) (fit : d+2 < 2^b)
    (kind : s.reg 8 = word b (request x).1) (key : (request x).2=g) :
    let t := execute emit s
    Out J s t d [x] ∧ Live J t p r (d+2) (c+1) g m := by
  intro t
  have mem : t.mem = ((s.write (word b d) (word b (request x).1)).write
      (word b (d+1)) (word b (request x).2)).mem := by
    change ((s.write (s.reg 2) (s.reg 8)).write
      (Bin.eval .add (s.reg 2) (s.reg 6)) (s.reg 7)).mem = _
    rw [h.dest,h.one,kind,key,h.key,Parser.add]
  obtain ⟨a,v,fr⟩ := Emit.stored mem fit
  have lo := h.gap
  refine ⟨⟨⟨a,v,trivial⟩,fun u _ hu => fr u hu⟩,
    ⟨⟨⟨h.read,h.left,?_,?_,h.base,h.marks,h.one⟩,?_,h.widthOK,by omega,fit⟩,h.key⟩⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 2) (s.reg 6)) (s.reg 6) = _
    rw [h.dest,h.one,Parser.add,Parser.add]
  · change Bin.eval .add (s.reg 3) (s.reg 6) = _
    rw [h.count,h.one,Parser.add]
  · intro w hw
    have := inside hw
    rw [fr _ (.inl (by rw [word_exact (by omega)];omega))]
    exact h.data _ hw

end WMI.Search.Atom

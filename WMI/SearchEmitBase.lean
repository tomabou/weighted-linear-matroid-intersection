import WMI.SearchEmitInterface

/-!
# Memory discipline for the online chronological emitter

The support engine occupies low addresses, followed by the immutable
seed array, an explicit control stack and the output event array. The
caller provides workspace capacity, not an output length. Writes above
the engine preserve the frozen representation; callback calls preserve
the stack and all output emitted so far.
-/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM

variable {b p z d k room : ℕ} {f : Frozen} {v : Node} {m : Marks} {s t : State b}
variable {ss : List Seed} {vs : Seen} {es : List Event} {E : Engine b f}

def init : List Op :=
  [.mov 10 142,.mov 11 152,.mov 12 161,.lit 13 0,.mov 14 162,.lit 15 0,
   .lit 16 1,.lit 17 2,.lit 18 1,.mov 20 152]
def save : List Op :=
  [.store 14 23,.alu .add 14 14 16,.store 14 24,.alu .add 14 14 16,.alu .add 15 15 16]
def seed : List Op :=
  [.lit 21 0,.lit 23 0,.load 24 10,.alu .add 10 10 16,.load 22 10,
    .alu .add 10 10 17,.alu .sub 11 11 16]
def peek : List Op :=
  [.alu .sub 23 12 17,.alu .sub 24 12 16,.load 21 23,.load 22 24]
def drop : List Op :=
  [.alu .sub 12 12 17,.alu .sub 13 13 16,.lit 23 4,
    .alu .add 23 21 23,.mov 24 22]
def push : List Op :=
  [.store 12 27,.alu .add 12 12 16,.store 12 28,.alu .add 12 12 16,
   .alu .add 13 13 16,.mov 23 27,.mov 24 28]
def check : List Op := [.lit 25 6,.alu .eq 25 27 25]
def reject : List Op := [.lit 23 1]
def win : List Op := [.lit 23 11,.lit 18 0]
def test : List Op := [.alu .add 20 11 13,.alu .mul 20 20 18]
def request := Cmd.branch 13 (block peek) (.seq (block seed) (block save))
def noChild := Cmd.branch 13 (.seq (block drop) (block save)) .skip
def closing := Cmd.seq (block check)
  (.seq (.branch 25 (block win) (block reject)) (block save))
def child := Cmd.seq (block push) (.seq (block save) (.branch 29 closing .skip))
def reply := Cmd.branch 27 child noChild
def body (engine : Cmd) :=
  Cmd.seq request (.seq engine (.seq reply (block test)))
def loop (engine : Cmd) := Cmd.loop 20 (body engine)
def code (engine : Cmd) := Cmd.seq (block init) (.seq (loop engine) (.op (.mov 164 15)))

structure Room (E : Engine b f) (z d room : ℕ) : Prop where
  width : 11 < 2^b
  stack : z+2*room ≤ d
  out : d+2*room < 2^b

structure Data (E : Engine b f) (s : State b) (p z d : ℕ)
    (ss : List Seed) (vs : Seen) (es : List Event) : Prop where
  seeds : SeedRAM.Tape s p ss
  stack : Parser.Tape s z (vs.reverse.map openTag)
  out : Parser.Tape s d es
  low : E.lo ≤ p
  mid : p+3*ss.length ≤ z
  cap : z+2*vs.length ≤ d
  high : d+2*es.length < 2^b

structure Regs (s : State b) (p z d : ℕ)
    (ss : List Seed) (vs : Seen) (es : List Event) : Prop where
  ptr : s.reg 10 = word b p
  roots : s.reg 11 = word b ss.length
  cursor : s.reg 12 = word b (z+2*vs.length)
  depth : s.reg 13 = word b vs.length
  dst : s.reg 14 = word b (d+2*es.length)
  count : s.reg 15 = word b es.length
  one : s.reg 16 = word b 1
  two : s.reg 17 = word b 2

structure Ready (E : Engine b f) (s : State b) (p z d : ℕ)
    (ss : List Seed) (vs : Seen) (es : List Event) (m : Marks) (k : ℕ) : Prop where
  data : Data E s p z d ss vs es
  reg : Regs s p z d ss vs es
  hold : E.hold s.mem m k

def Keep (E : Engine b f) (s t : State b) :=
  (∀ j : Reg, j.val ≥ 100 → t.reg j = s.reg j) ∧
  (∀ z : Word b, z.val < E.lo → t.mem z = s.mem z)

theorem Keep.protect (g : Keep E s t) : Protected E s t :=
  ⟨g.1,fun z hz => g.2 z (hz.trans_le E.split)⟩

theorem Keep.join {w : State b} (g : Keep E s t) (h : Keep E t w) : Keep E s w :=
  ⟨fun i hi => (h.1 i hi).trans (g.1 i hi),fun i hi => (h.2 i hi).trans (g.2 i hi)⟩

theorem later (j : Reg) (hj : j.val ≥ 100) (d : Reg) (hd : d.val < 100) : j ≠ d :=
  by rintro rfl;omega

theorem Data.upper (h : Data E s p z d ss vs es)
    (fr : ∀ j : Word b, E.lo ≤ j.val → t.mem j = s.mem j) : Data E t p z d ss vs es := by
  have hl := h.low;have hm := h.mid;have hc := h.cap;have hh := h.high
  refine ⟨Seeds.frame h.seeds hl (by omega) fr,Tape.upper h.stack (by omega) ?_ fr,
    Tape.upper h.out (by omega) hh fr,hl,hm,hc,hh⟩
  rw [List.length_map,List.length_reverse];omega

theorem Data.lower (h : Data E s p z d ss vs es)
    (fr : ∀ j : Word b, j.val < d+2*es.length → t.mem j = s.mem j) :
    Data E t p z d ss vs es := by
  have hhi := h.high; have hm := h.mid;have hc := h.cap
  have seeds : SeedRAM.Tape t p ss := by
    suffices ∀ a ys, SeedRAM.Tape s a ys → a+3*ys.length ≤ z → SeedRAM.Tape t a ys from
      this _ _ h.seeds hm
    intro a ys input
    induction ys generalizing a with
    | nil => intro; trivial
    | cons x xs ih =>
      intro fit
      rw [List.length_cons] at fit
      obtain ⟨⟨g,root,idx,lab,side⟩,tail⟩ := input
      refine ⟨⟨g,root,?_,?_,?_⟩,ih _ tail (by omega)⟩
      all_goals rwa [fr _ (by rw [word_exact (by omega)];omega)]
  refine ⟨seeds,h.stack.frame fr ?_ hhi,h.out.frame fr le_rfl hhi,h.low,hm,hc,hhi⟩
  rw [List.length_map,List.length_reverse];omega

theorem Regs.match_ (h : Regs s p z d ss vs es)
    (fr : ∀ j : Reg, Pinned j → t.reg j = s.reg j) :
    Regs t p z d ss vs es := by
  constructor <;> rw [fr _ (by unfold Pinned;decide)]
  · exact h.ptr
  · exact h.roots
  · exact h.cursor
  · exact h.depth
  · exact h.dst
  · exact h.count
  · exact h.one
  · exact h.two

theorem below {d : ℕ} {q : ℕ} (w : q < 2^b) (hz : d < q) : word b d ≠ word b q := by
  intro he
  have := congrArg Fin.val he
  rw [word_exact (hz.trans w),word_exact w] at this
  omega

theorem stored {i x y : ℕ}
    (mem : t.mem = ((s.write (word b i) (word b x)).write (word b (i+1)) (word b y)).mem)
    (space : i+2 < 2^b) :
    t.mem (word b i) = word b x ∧ t.mem (word b (i+1)) = word b y ∧
      Parser.Frame s t i 2 := by
  refine ⟨?_,?_,?_⟩
  · rw [mem,State.write_ne _ _ (below (by omega) (by omega)),State.write_eq]
  · rw [mem,State.write_eq]
  · intro z hz
    have neq (j : ℕ) (hj : j = i ∨ j = i+1) : z ≠ word b j := by
      rintro rfl
      rw [word_exact (by omega)] at hz
      omega
    rw [mem,State.write_ne _ _ (neq (i+1) (.inr rfl)),State.write_ne _ _ (neq i (.inl rfl))]

end WMI.Search.Emit


import WMI.SearchEmitFlight

/-!
# The local support callback ABI

Memory below `lo` belongs to the support engine; only [first,lo) may
be used as its mutable working store. The graph, seed and inverse
arrays are not supplied as a transcript. A callback is universally
quantified over represented mark states and legal *individual* probes.
It accounts for its entire execution, including writes and control.
A potential permits a sequential row iterator to spend its
first-entry charge on later resumptions. Failed probes may not
recharge a source.
-/
namespace WMI.Search.Emit
open Cut Cut.Frozen Stack WMI.RAM

variable {b p d k u n : ℕ} {f : Frozen} {v : Node} {m : Marks} {s t : State b}
variable {ss : List Seed} {vs : Seen} {es : List Event}

/-- A root probe is distinguished by role 0; top probes carry the
actual nonzero role 3,4,5 or 6. -/
def Port (s : State b) : Probe → Prop
  | .root g => s.reg 21 = word b 0 ∧ s.reg 22 = word b g
  | .top v => s.reg 21 = word b (knd v) ∧ s.reg 22 = word b (Parser.label v)

/-- A found child has a role, label and one eligibility bit. No
terminal bit is read. No child is encoded by the zero role. -/
def Reply (f : Frozen) (t : State b) : Option Node → Prop
  | none => t.reg 27 = word b 0
  | some v => t.reg 27 = word b (knd v) ∧ t.reg 28 = word b (Parser.label v) ∧
       t.reg 29 = word b (leaf f v).toNat

def after (f : Frozen) (m : Marks) : Option Node → Marks
  | none => m
  | some v => f.mark m v

structure Fees where
  unit : ℕ
  left : ℕ
  right : ℕ

def Fees.extra (F : Fees) : Option Node → ℕ
  | some (.source false _) => F.left
  | some (.source true _) => F.right
  | _ => 0

def Fees.toll (F : Fees) : Event → ℕ
  | .enter false _ => F.left
  | .enter true _ => F.right
  | _ => 0

def Fees.cost (F : Fees) (es : List Event) :=
  (50+F.unit)*es.length + (es.map F.toll).sum

theorem Fees.add (F : Fees) (xs ys : List Event) : F.cost (xs ++ ys) = F.cost xs + F.cost ys := by
  simp only [Fees.cost,List.length_append,List.map_append,List.sum_append,Nat.mul_add]
  omega

theorem Fees.answer (F : Fees) (ts : List Tick) :
    F.cost (Search.answer ts) = (50+F.unit)*(Search.answer ts).length +
      F.left * quantity false ts + F.right * quantity true ts := by
  induction ts with
  | nil => simp [Search.answer,quantity,Fees.cost]
  | cons t ts ih =>
    rw [Search.answer,quantity,quantity]
    unfold total
    unfold Fees.cost at ih ⊢
    cases t.event with
    | enter i g =>
      cases i <;> simp [Search.cost,Fees.toll,Nat.mul_add] <;> omega
    | _ => simp [Search.cost,Fees.toll,Nat.mul_add] <;> omega

def Safe (ok : Node → Prop) : Probe → Prop
  | .root g => ok (.source false g)
  | .top v => ok v

/-- A suspended frame can only be resumed after the node was marked. -/
def Access (f : Frozen) (m : Marks) : Probe → Prop
  | .root _ => True
  | .top v => f.Was m v

def Pinned (z : Reg) := (10 ≤ z.val ∧ z.val ≤ 22) ∨ z.val ≥ 100

/-- `hold` can specify arbitrary internal support representations.
Counters and validity are insensitive to any writes above the engine.
Scratch registers and future results are not available as an input. -/
structure Engine (b : ℕ) (f : Frozen) where
  code : Cmd
  first : ℕ
  lo : ℕ
  split : first ≤ lo
  fees : Fees
  ok : Node → Prop
  closed : ∀ v, ok v → ∀ z ∈ f.kids v, ok z
  hold : (Word b → Word b) → Marks → ℕ → Prop
  stable : ∀ {x y : Word b → Word b} {m k},
    (∀ z : Word b, z.val < lo → y z=x z) → hold x m k → hold y m k
  execute : ∀ (s : State b) (m : Marks) (k : ℕ) (q : Probe),
    hold s.mem m k → Safe ok q → Access f m q → Port s q →
    let c := lookup f m q
    ∃ (t : State b) (clocks k' : ℕ),
      Exec code s clocks t ∧ clocks+k' ≤ k+fees.unit+fees.extra c ∧
      hold t.mem (after f m c) k' ∧ Reply f t c ∧
      (∀ j : Reg, Pinned j → t.reg j = s.reg j) ∧
      (∀ z : Word b, z.val < first ∨ lo ≤ z.val → t.mem z = s.mem z)

def Protected (E : Engine b f) (s t : State b) :=
  (∀ j : Reg, j.val ≥ 100 → t.reg j = s.reg j) ∧
  (∀ z : Word b, z.val < E.first → t.mem z = s.mem z)

variable {E : Engine b f}

theorem Protected.trans {w : State b} (h : Protected E s t) (g : Protected E t w) :
    Protected E s w :=
  ⟨fun j hj => (g.1 j hj).trans (h.1 j hj),fun z hz => (g.2 z hz).trans (h.2 z hz)⟩

theorem Protected.id (E : Engine b f) (s : State b) : Protected E s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Seeds.frame (x : SeedRAM.Tape s p ss) (low : u ≤ p)
    (space : p+3*ss.length < 2^b) (fr : ∀ z : Word b, u ≤ z.val → t.mem z=s.mem z) :
    SeedRAM.Tape t p ss := by
  induction ss generalizing p with
  | nil => trivial
  | cons a ss ih =>
    rw [List.length_cons] at space
    obtain ⟨⟨g,root,idx,lab,side⟩,tail⟩ := x
    refine ⟨⟨g,root,?_,?_,?_⟩,ih tail (by omega) (by omega)⟩
    all_goals rwa [fr _ (by rw [word_exact (by omega)];omega)]

theorem Tape.upper (x : Parser.Tape s p es) (low : u ≤ p)
    (space : p+2*es.length < 2^b) (fr : ∀ z : Word b, u ≤ z.val → t.mem z=s.mem z) :
    Parser.Tape t p es := by
  induction es generalizing p with
  | nil => trivial
  | cons a es ih =>
    rw [List.length_cons] at space
    obtain ⟨idx,lab,tail⟩ := x
    refine ⟨?_,?_,ih tail (by omega) (by omega)⟩
    all_goals rwa [fr _ (by rw [word_exact (by omega)];omega)]

theorem Tape.append {tail : List Event} (left : Parser.Tape s p es)
    (right : Parser.Tape s (p+2*es.length) tail) : Parser.Tape s p (es ++ tail) := by
  induction es generalizing p with
  | nil => simpa using right
  | cons a es ih =>
    rw [List.length_cons,show p+2*(es.length+1) = p+2+2*es.length by omega] at right
    exact ⟨left.1,left.2.1,ih left.2.2 right⟩

end WMI.Search.Emit


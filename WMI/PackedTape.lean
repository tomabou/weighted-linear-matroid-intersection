import WMI.Packed

/-!
# A fixed RAM interpreter for packed arithmetic circuits

A gate occupies four memory words (operation, left, right, destination).
Arithmetic executes by the bitplane blocks verified in WMI.Packed. Every
gate pays for fetching operands, looping and branching. No run-time code
generation or size-dependent immediate is used by this interpreter.

This file treats the circuit description as RAM data. Producing the circuit
and laying out the input values are separate tasks, not included in the
execution bound below.
-/
namespace WMI.Packed.Tape

open WMI.RAM
variable {F : Type} {b m : Nat}

/-- Number of wires is m; every wire occupies q consecutive memory words. -/
def base (c : Codec F) (b : Nat) (w : Fin m) := word b (w.val * c.symbols.length)

structure Layout (c : Codec F) (m b : Nat) : Prop where
  fit : m * c.symbols.length ≤ 2^b
  inj : ∀ x y, c.index x = c.index y → x = y
  small : ∀ x, c.index x < c.symbols.length

theorem fin_layout (m q b : Nat) (h : m * q ≤ 2^b) : Layout (Codec.fin q) m b :=
  ⟨by simpa [Codec.fin], fun _ _ he => Fin.ext he, fun _ => by simp [Codec.fin]⟩

variable {c : Codec F}

private theorem raw_lt (c : Codec F) (x : F) (w : Fin m)
    (hx : c.index x < c.symbols.length) :
    w.val * c.symbols.length + c.index x < m * c.symbols.length := by
  have h := Nat.mul_le_mul_right c.symbols.length (show w.val + 1 ≤ m from w.isLt)
  rw [Nat.succ_mul] at h
  omega

theorem Layout.address (h : Layout c m b) (w : Fin m) (x : F) :
    (slot c (base c b w) x).val = w.val * c.symbols.length + c.index x := by
  have hx := Nat.lt_of_lt_of_le (raw_lt c x w (h.small x)) h.fit
  change (word b ((word b (w.val * c.symbols.length)).val + (word b (c.index x)).val)).val = _
  rw [word_exact (show w.val * c.symbols.length < 2^b by omega),
    word_exact (show c.index x < 2^b by omega), word_exact hx]

theorem Layout.bound (h : Layout c m b) (w : Fin m) (x : F) :
    (slot c (base c b w) x).val < m * c.symbols.length := by
  rw [h.address]
  exact raw_lt c x w (h.small x)

theorem Layout.unique (h : Layout c m b) (w : Fin m) (x y : F)
    (he : slot c (base c b w) x = slot c (base c b w) y) : x = y := by
  apply h.inj
  have h' := congrArg Fin.val he
  rw [h.address, h.address] at h'
  omega

private theorem Layout.ordered (h : Layout c m b) {w v : Fin m}
    (hw : w.val < v.val) (x y : F) :
    (slot c (base c b w) x).val < (slot c (base c b v) y).val := by
  rw [h.address, h.address]
  have hl := Nat.mul_le_mul_right c.symbols.length (show w.val + 1 ≤ v.val from hw)
  rw [Nat.succ_mul] at hl
  have := h.small x
  omega

theorem Layout.disjoint (h : Layout c m b) {w v : Fin m}
    (hw : w ≠ v) (x y : F) : slot c (base c b w) x ≠ slot c (base c b v) y := by
  intro he
  have he' := congrArg Fin.val he
  rcases Nat.lt_or_gt_of_ne (show w.val ≠ v.val from fun e => hw (Fin.ext e)) with e | e
  · exact (Nat.ne_of_lt (h.ordered e x y)) he'
  · exact (Nat.ne_of_lt (h.ordered e y x)) he'.symm

structure Gate (m : Nat) where
  isMul : Bool
  left : Fin m
  right : Fin m
  dst : Fin m
  left_ne : left ≠ dst
  right_ne : right ≠ dst

/-- The optional value distinguishes a dirty wire from a known value.
An instruction depending on dirty inputs yields no certified information. -/
abbrev Values (F : Type) (m : Nat) := Fin m → Option F

def Gate.op (g : Gate m) (add mul : F → F → F) := if g.isMul then mul else add

def Gate.step (g : Gate m) (add mul : F → F → F) (v : Values F m) : Values F m :=
  fun w => if w = g.dst then
    (v g.left).bind (fun x => (v g.right).map (fun y => g.op add mul x y))
  else v w

def Represents (c : Codec F) (s : State b) (i : Fin b) (v : Values F m) : Prop :=
  ∀ w x, v w = some x → Enc c s (base c b w) i x

def cost (c : Codec F) := c.symbols.length * 4 + c.symbols.length * c.symbols.length * 12

theorem circuit_step (add mul : F → F → F) (g : Gate m)
    {s : State b} (h : Layout c m b) (hl : s.reg 0 = base c b g.left)
    (hr : s.reg 1 = base c b g.right) (hd : s.reg 2 = base c b g.dst) :
    let t := execute (code c (g.op add mul)) s
    Exec (block (code c (g.op add mul))) s (cost c) t ∧
    (∀ a, m * c.symbols.length ≤ a.val → t.mem a = s.mem a) ∧
    ∀ (i : Fin b) (v : Values F m), Represents c s i v →
      Represents c t i (g.step add mul v) := by
  have ha : ABI c s (base c b g.left) (base c b g.right) (base c b g.dst) :=
    ⟨hl, hr, hd, h.unique _, h.disjoint g.left_ne, h.disjoint g.right_ne⟩
  obtain ⟨he, _, hf, hv⟩ := run (g.op add mul) ha
  refine ⟨he, ?_, ?_⟩
  · intro a hbound
    apply hf
    intro x hx
    rw [hx] at hbound
    exact Nat.not_le_of_gt (h.bound _ _) hbound
  · intro i v hv' w x hx
    unfold Gate.step at hx
    split at hx
    · rename_i heq
      subst w
      cases h₁ : v g.left with
      | none => simp [h₁] at hx
      | some l =>
        cases h₂ : v g.right with
        | none => simp [h₁, h₂] at hx
        | some r =>
          simp [h₁, h₂] at hx
          subst x
          exact hv i l r (hv' _ _ h₁) (hv' _ _ h₂)
    · rename_i hw
      intro y
      unfold hit
      rw [hf _ (h.disjoint hw y)]
      exact hv' _ _ hx y

/-! ## Loading the tape -/

def Loaded (c : Codec F) (s : State b) (pc : Nat) : List (Gate m) → Prop
  | [] => True
  | g :: gs =>
    s.mem (word b pc) = word b g.isMul.toNat ∧
    s.mem (word b (pc+1)) = base c b g.left ∧
    s.mem (word b (pc+2)) = base c b g.right ∧
    s.mem (word b (pc+3)) = base c b g.dst ∧
    Loaded c s (pc+4) gs

private theorem Loaded.frame {s t : State b} {pc : Nat} {gs : List (Gate m)}
    (h : Loaded c s pc gs)
    (lo : m * c.symbols.length ≤ pc)
    (hi : pc + 4 * gs.length ≤ 2^b)
    (hf : ∀ a : Word b, m * c.symbols.length ≤ a.val → t.mem a = s.mem a) :
    Loaded c t pc gs := by
  induction gs generalizing pc with
  | nil => trivial
  | cons g gs ih =>
    rw [List.length_cons] at hi
    have he (i : Nat) (hi' : i < 4) :
        t.mem (word b (pc+i)) = s.mem (word b (pc+i)) := by
      apply hf
      rw [word_exact (show pc+i < 2^b by omega)]
      omega
    obtain ⟨h₀, h₁, h₂, h₃, htail⟩ := h
    exact ⟨(he 0 (by decide)).trans h₀, (he 1 (by decide)).trans h₁,
      (he 2 (by decide)).trans h₂, (he 3 (by decide)).trans h₃, ih htail (by omega) (by omega)⟩

/-- Registers 6, 7, 8, 9 contain cursor, remaining count, 1 and opcode. -/
def fetch : List Op :=
  [.load 9 6, .alu .add 6 6 8, .load 0 6, .alu .add 6 6 8,
   .load 1 6, .alu .add 6 6 8, .load 2 6, .alu .add 6 6 8, .alu .sub 7 7 8]

private theorem inc {i : Nat} (hi : i < 2^b) (hb : 1 < 2^b) :
    Bin.eval .add (word b i) (word b 1) = word b (i+1) := by
  simp only [Bin.eval, word_exact hi, word_exact hb]

private theorem dec {n : Nat} (hn : n + 1 < 2^b) (hb : 1 < 2^b) :
    Bin.eval .sub (word b (n+1)) (word b 1) = word b n := by
  simp only [Bin.eval, word_exact hn, word_exact hb]
  apply Fin.ext
  rw [word_val, word_val, show n + 1 + 2^b - 1 = n + 2^b by omega, Nat.add_mod_right]

private theorem fetched {s : State b} {pc : Nat} {g : Gate m} {gs : List (Gate m)}
    (h : Loaded c s pc (g :: gs)) (hi : pc + 4 * (g :: gs).length ≤ 2^b)
    (hp : s.reg 6 = word b pc) (hn : s.reg 7 = word b (g :: gs).length)
    (he : s.reg 8 = word b 1) :
    let t := execute fetch s
    t.reg 0 = base c b g.left ∧ t.reg 1 = base c b g.right ∧ t.reg 2 = base c b g.dst ∧
    t.reg 6 = word b (pc+4) ∧ t.reg 7 = word b gs.length ∧ t.reg 8 = word b 1 ∧
    t.reg 9 = word b g.isMul.toNat := by
  rw [List.length_cons] at hi hn
  have hb : 1 < 2^b := by omega
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := h
  let p₁ := Bin.eval .add (s.reg 6) (s.reg 8)
  let p₂ := Bin.eval .add p₁ (s.reg 8)
  let p₃ := Bin.eval .add p₂ (s.reg 8)
  let p₄ := Bin.eval .add p₃ (s.reg 8)
  have e₁ : p₁ = word b (pc+1) := by
    unfold p₁; rw [hp, he, inc (by omega) hb]
  have e₂ : p₂ = word b (pc+2) := by
    unfold p₂; rw [e₁, he, inc (by omega) hb]
  have e₃ : p₃ = word b (pc+3) := by
    unfold p₃; rw [e₂, he, inc (by omega) hb]
  have e₄ : p₄ = word b (pc+4) := by
    unfold p₄; rw [e₃, he, inc (by omega) hb]
  have e₅ : Bin.eval .sub (s.reg 7) (s.reg 8) = word b gs.length := by
    rw [hn, he, dec (by omega) hb]
  exact ⟨(congrArg s.mem e₁).trans h₁, (congrArg s.mem e₂).trans h₂,
    (congrArg s.mem e₃).trans h₃, e₄, e₅, he, (congrArg s.mem hp).trans h₀⟩

/-! ## The size-independent loop -/

def dispatch (c : Codec F) (add mul : F → F → F) : Cmd :=
  .branch 9 (block (code c mul)) (block (code c add))

def body (c : Codec F) (add mul : F → F → F) : Cmd :=
  .seq (block fetch) (dispatch c add mul)

/-- Register 8 is initialized to one; registers 6 and 7 are arguments. -/
def program (c : Codec F) (add mul : F → F → F) : Cmd :=
  .seq (.op (.lit 8 1)) (.loop 7 (body c add mul))

def ticks (c : Codec F) : List (Gate m) → Nat
  | [] => 1
  | g :: gs => 1 + (9 + (1 + cost c + g.isMul.toNat)) + 1 + ticks c gs

theorem ticks_bound (gs : List (Gate m)) :
    ticks c gs ≤ 1 + gs.length * (13 + cost c) := by
  induction gs with
  | nil => simp [ticks]
  | cons g gs ih =>
    rw [ticks, List.length_cons, Nat.succ_mul]
    have hbit : g.isMul.toNat ≤ 1 := by cases g.isMul <;> decide
    omega

private theorem dispatched {s : State b} {g : Gate m} {add mul : F → F → F}
    (hb : 1 < 2^b) (hp : s.reg 9 = word b g.isMul.toNat) :
    Exec (dispatch c add mul) s (1 + cost c + g.isMul.toNat)
      (execute (code c (g.op add mul)) s) := by
  have he (f : F → F → F) :
      Exec (block (code c f)) s (cost c) (execute (code c f) s) := by
    unfold cost
    rw [← code_length c f]
    exact block_exec _ _
  unfold dispatch Gate.op
  cases hg : g.isMul with
  | false =>
    rw [hg] at hp
    exact .no hp (he add)
  | true =>
    rw [hg] at hp
    apply Exec.yes _ (he mul)
    intro heq
    have hh := congrArg Fin.val (hp.symm.trans heq)
    change (word b 1).val = (word b 0).val at hh
    rw [word_exact hb, word_exact (show 0 < 2^b by omega)] at hh
    contradiction

def eval (add mul : F → F → F) (gs : List (Gate m)) (v : Values F m) : Values F m :=
  gs.foldl (fun z g => g.step add mul z) v

def Preserves (c : Codec F) (m : Nat) (s t : State b) : Prop :=
  ∀ a : Word b, m * c.symbols.length ≤ a.val → t.mem a = s.mem a

private theorem loop_exec (add mul : F → F → F) (gs : List (Gate m))
    {pc : Nat} {s : State b}
    (h : Layout c m b) (ht : Loaded c s pc gs) (lo : m * c.symbols.length ≤ pc)
    (hi : pc + 4 * gs.length ≤ 2^b) (hp : s.reg 6 = word b pc)
    (hn : s.reg 7 = word b gs.length) (he : s.reg 8 = word b 1) :
    ∃ t, Exec (.loop 7 (body c add mul)) s (ticks c gs) t ∧ Preserves c m s t ∧
      ∀ (i : Fin b) (v : Values F m), Represents c s i v →
        Represents c t i (eval add mul gs v) := by
  induction gs generalizing s pc with
  | nil => exact ⟨s, .stop hn, fun _ _ => rfl, fun _ _ h' => h'⟩
  | cons g gs ih =>
    let u := execute fetch s
    let v := execute (code c (g.op add mul)) u
    have high := hi
    rw [List.length_cons] at high
    have hb : 1 < 2^b := by omega
    have hne : s.reg 7 ≠ word b 0 := by
      rw [hn, List.length_cons]
      intro hh
      have h' := congrArg Fin.val hh
      rw [word_exact (show gs.length + 1 < 2^b by omega),
        word_exact (show 0 < 2^b by omega)] at h'
      omega
    obtain ⟨h₀, h₁, h₂, h₆, h₇, h₈, h₉⟩ := fetched ht hi hp hn he
    obtain ⟨_, hf, hv⟩ := circuit_step add mul g h h₀ h₁ h₂
    have hbody : Exec (body c add mul) s (9 + (1 + cost c + g.isMul.toNat)) v :=
      .seq (block_exec fetch s) (dispatched hb h₉)
    have hp' : v.reg 6 = word b (pc+4) := (keep _ _ u 6 (by decide)).trans h₆
    have hn' : v.reg 7 = word b gs.length := (keep _ _ u 7 (by decide)).trans h₇
    have he' : v.reg 8 = word b 1 := (keep _ _ u 8 (by decide)).trans h₈
    have hfram : Preserves c m s v := hf
    have ht' : Loaded c v (pc+4) gs :=
      Loaded.frame ht.2.2.2.2 (by omega) (by omega) hfram
    obtain ⟨t, hrun, hframe, hcor⟩ := ih ht' (by omega) (by omega) hp' hn' he'
    exact ⟨t, .more hne hbody hrun, fun a hx => (hframe a hx).trans (hfram a hx),
      fun i ρ hρ => hcor i (g.step add mul ρ) (hv i ρ hρ)⟩

/-- Uniform RAM execution of a supplied scalar arithmetic trace. In one pass
all b lanes independently follow the same trace. The time is at most
2 + (13 + 4q + 12q²) · #gates. -/
theorem program_exec (add mul : F → F → F) (gs : List (Gate m))
    {pc : Nat} {s : State b}
    (h : Layout c m b) (ht : Loaded c s pc gs) (lo : m * c.symbols.length ≤ pc)
    (hi : pc + 4 * gs.length ≤ 2^b) (hp : s.reg 6 = word b pc)
    (hn : s.reg 7 = word b gs.length) :
    ∃ t, Exec (program c add mul) s (1 + ticks c gs) t ∧
      1 + ticks c gs ≤ 2 + gs.length * (13 + cost c) ∧ Preserves c m s t ∧
      ∀ (i : Fin b) (v : Values F m), Represents c s i v →
        Represents c t i (eval add mul gs v) := by
  let u := s.put 8 (word b 1)
  have ht' : Loaded c u pc gs := ht.frame lo hi (fun _ _ => rfl)
  obtain ⟨t, hex, hfr, hv⟩ := loop_exec add mul gs h ht' lo hi hp hn rfl
  have := ticks_bound (c := c) gs
  exact ⟨t, .seq .op hex, by omega, hfr, hv⟩

end WMI.Packed.Tape

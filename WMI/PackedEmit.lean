import WMI.PackedRows

/-!
# Arithmetic tape emission primitives

The producer receives numerical wire IDs, not prewritten gate records.
The consumer is the fixed interpreter of WMI.Packed.Tape. This module
only handles emission, not the choice of the full recursive schedule.
-/
namespace WMI.Packed.Emit
open WMI.RAM WMI.Packed.Tape WMI.Packed.Load

variable {F : Type} {b m pc q : ℕ} {s t u : State b} {c : Codec F}

/-- A newly written contiguous segment, with a frame for composition.
The cursor is allowed to wrap only after the last occupied word. -/
structure Written (c : Codec F) (s t : State b) (pc : ℕ) (gs : List (Gate m)) : Prop where
  fit : pc + 4 * gs.length ≤ 2^b
  data : Loaded c t pc gs
  frame : Outside s t pc (4 * gs.length)
  cursor : t.reg 20 = word b (pc + 4 * gs.length)

private theorem reframe {gs : List (Gate m)} (h : Loaded c t pc gs)
    (fit : pc + 4 * gs.length ≤ 2^b)
    (hf : ∀ a : Word b, a.val < pc + 4 * gs.length → u.mem a = t.mem a) :
    Loaded c u pc gs := by
  induction gs generalizing pc with
  | nil => trivial
  | cons g gs ih =>
    rw [List.length_cons] at fit hf
    have he (i : ℕ) (hi : i < 4) :
        u.mem (word b (pc+i)) = t.mem (word b (pc+i)) := by
      apply hf
      rw [word_exact (by omega)]
      omega
    obtain ⟨h₀,h₁,h₂,h₃,ht⟩ := h
    exact ⟨(he 0 (by decide)).trans h₀,(he 1 (by decide)).trans h₁,
      (he 2 (by decide)).trans h₂,(he 3 (by decide)).trans h₃,
      ih ht (by omega) (fun a ha => hf a (by omega))⟩

private theorem chain {gs hs : List (Gate m)} (h : Loaded c s pc gs)
    (k : Loaded c s (pc+4*gs.length) hs) : Loaded c s pc (gs ++ hs) := by
  induction gs generalizing pc with
  | nil => simpa using k
  | cons g gs ih =>
    rw [List.length_cons, show pc+4*(gs.length+1) = pc+4+4*gs.length by omega] at k
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ih h.2.2.2.2 k⟩

theorem Written.append {gs hs : List (Gate m)} (h : Written c s t pc gs)
    (k : Written c t u (pc+4*gs.length) hs) : Written c s u pc (gs ++ hs) := by
  have fit := k.fit
  have hr := reframe h.data h.fit (fun a ha => k.frame a (Or.inl ha))
  refine ⟨by rw [List.length_append]; omega,chain hr k.data,?_,?_⟩
  · intro a ha
    rw [List.length_append] at ha
    exact (k.frame a (by omega)).trans (h.frame a (by omega))
  · rw [k.cursor,List.length_append]
    congr 1
    omega

/-- r20 = output cursor, r21 = op, r22..24 = left, right, destination
wire numbers. Scratch r25..27 = q, one, scaled pointer. -/
def emit (q : ℕ) : List Op :=
  [.lit 25 q, .lit 26 1,
   .store 20 21, .alu .add 20 20 26,
   .alu .mul 27 22 25, .store 20 27, .alu .add 20 20 26,
   .alu .mul 27 23 25, .store 20 27, .alu .add 20 20 26,
   .alu .mul 27 24 25, .store 20 27, .alu .add 20 20 26]

structure Ready (s : State b) (pc : ℕ) (g : Gate m) : Prop where
  ptr : s.reg 20 = word b pc
  opcode : s.reg 21 = word b g.isMul.toNat
  left : s.reg 22 = word b g.left.val
  right : s.reg 23 = word b g.right.val
  dest : s.reg 24 = word b g.dst.val

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

private def inc (x : Word b) := Bin.eval .add x (word b 1)

theorem write (c : Codec F) {g : Gate m} (h : Ready s pc g) (fit : pc+4 ≤ 2^b) :
    let w := execute (emit c.symbols.length) s
    Exec (block (emit c.symbols.length)) s 13 w ∧ Written c s w pc [g] := by
  intro w
  let Q := word b c.symbols.length
  let p := s.reg 20
  have h₁ : inc p = word b (pc+1) := by unfold inc p; rw [h.ptr,add]
  have h₂ : inc (inc p) = word b (pc+2) := by
    change Bin.eval .add (inc p) _ = _; rw [h₁,add]
  have h₃ : inc (inc (inc p)) = word b (pc+3) := by
    change Bin.eval .add (inc (inc p)) _ = _; rw [h₂,add]
  have hm : w.mem =
      ((((s.write (word b pc) (word b g.isMul.toNat)).write
        (word b (pc+1)) (base c b g.left)).write
        (word b (pc+2)) (base c b g.right)).write
        (word b (pc+3)) (base c b g.dst)).mem := by
    change ((((s.write (s.reg 20) (s.reg 21)).write (inc p) (Bin.eval .mul (s.reg 22) Q)).write
      (inc (inc p)) (Bin.eval .mul (s.reg 23) Q)).write
      (inc (inc (inc p))) (Bin.eval .mul (s.reg 24) Q)).mem = _
    unfold Q
    rw [h₃,h₂,h₁,h.ptr,h.opcode,h.left,h.right,h.dest,mul,mul,mul]
    rfl
  have nd (i j : ℕ) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
      word b (pc+i) ≠ word b (pc+j) := by
    intro e
    have hh := congrArg Fin.val e
    rw [word_exact (by omega),word_exact (by omega)] at hh
    omega
  have nd0 (j : ℕ) (hj : j < 4) (hn : 0 ≠ j) : word b pc ≠ word b (pc+j) := nd 0 j (by decide) hj hn
  refine ⟨block_exec _ _,fit,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,trivial⟩
    · rw [hm,State.write_ne _ _ (nd0 3 (by decide) (by decide)),
        State.write_ne _ _ (nd0 2 (by decide) (by decide)),
        State.write_ne _ _ (nd0 1 (by decide) (by decide)),State.write_eq]
    · rw [hm,State.write_ne _ _ (nd 1 3 (by decide) (by decide) (by decide)),
        State.write_ne _ _ (nd 1 2 (by decide) (by decide) (by decide)),State.write_eq]
    · rw [hm,State.write_ne _ _ (nd 2 3 (by decide) (by decide) (by decide)),State.write_eq]
    · rw [hm,State.write_eq]
  · intro a ha
    change a.val < pc ∨ pc+4 ≤ a.val at ha
    have he (i : ℕ) (hi : i < 4) : a ≠ word b (pc+i) := by
      intro e
      rw [e,word_exact (by omega)] at ha
      omega
    rw [hm,State.write_ne _ _ (he 3 (by decide)),State.write_ne _ _ (he 2 (by decide)),
      State.write_ne _ _ (he 1 (by decide)),State.write_ne _ _ (show a ≠ word b pc from he 0 (by decide))]
  · change Bin.eval .add (inc (inc (inc p))) (word b 1) = _
    rw [h₃,add]
    rfl

/-! ## Affine streams

Each of the three wire addresses follows its own arithmetic progression.
Zero stride broadcasts a fixed coefficient wire. This instruction loop is
independent of the strides, number of records and matrix dimensions.
-/

structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ

def Triple.step (p d : Triple) : Triple := ⟨p.x+d.x,p.y+d.y,p.z+d.z⟩

def Pattern (op : Bool) (d : Triple) : Triple → List (Gate m) → Prop
  | _, [] => True
  | p, g::gs =>
    g.isMul = op ∧ g.left.val = p.x ∧ g.right.val = p.y ∧ g.dst.val = p.z ∧
    Pattern op d (p.step d) gs

def advance : List Op :=
  [.alu .add 22 22 28, .alu .add 23 23 29, .alu .add 24 24 30, .alu .sub 31 31 26]

def stream (q : ℕ) : Cmd := .loop 31 (.seq (block (emit q)) (block advance))

structure Prep (s : State b) (pc : ℕ) (op : Bool) (p d : Triple) (n : ℕ) : Prop where
  ptr : s.reg 20 = word b pc
  opcode : s.reg 21 = word b op.toNat
  left : s.reg 22 = word b p.x
  right : s.reg 23 = word b p.y
  dest : s.reg 24 = word b p.z
  dx : s.reg 28 = word b d.x
  dy : s.reg 29 = word b d.y
  dz : s.reg 30 = word b d.z
  count : s.reg 31 = word b n

private theorem sub {n : ℕ} (h : n+1 < 2^b) :
    Bin.eval .sub (word b (n+1)) (word b 1) = word b n := by
  rw [Bin.eval, word_exact h, word_exact (show 1 < 2^b by omega)]
  apply Fin.ext
  rw [word_val, word_val, show n + 1 + 2^b - 1 = n + 2^b by omega, Nat.add_mod_right]

theorem stream_exec (c : Codec F) {gs : List (Gate m)} {op : Bool} {p d : Triple}
    (hp : Pattern op d p gs) (h : Prep s pc op p d gs.length)
    (fit : pc+4*gs.length ≤ 2^b) :
    ∃ t, Exec (stream c.symbols.length) s (1+19*gs.length) t ∧ Written c s t pc gs := by
  induction gs generalizing s pc p with
  | nil =>
    exact ⟨s,.stop h.count,fit,trivial,fun _ _ => rfl,h.ptr⟩
  | cons g gs ih =>
    rw [List.length_cons] at fit
    obtain ⟨ho,hx,hy,hz,ht⟩ := hp
    have hr : Ready s pc g :=
      ⟨h.ptr,by rw [ho,h.opcode],by rw [hx,h.left],by rw [hy,h.right],by rw [hz,h.dest]⟩
    obtain ⟨he,hw⟩ := write c hr (by omega)
    let v := execute (emit c.symbols.length) s
    let u := execute advance v
    have h₁ : Prep u (pc+4) op (p.step d) d gs.length := by
      refine ⟨hw.cursor,h.opcode,?_,?_,?_,h.dx,h.dy,h.dz,?_⟩
      · change Bin.eval .add (s.reg 22) (s.reg 28) = _
        rw [h.left,h.dx,add]
        rfl
      · change Bin.eval .add (s.reg 23) (s.reg 29) = _
        rw [h.right,h.dy,add]
        rfl
      · change Bin.eval .add (s.reg 24) (s.reg 30) = _
        rw [h.dest,h.dz,add]
        rfl
      · change Bin.eval .sub (s.reg 31) (word b 1) = _
        rw [h.count,List.length_cons,sub (by omega)]
    have hc : Written c s u pc [g] := ⟨hw.fit,hw.data,hw.frame,hw.cursor⟩
    obtain ⟨t,h₂,h₃⟩ := ih ht h₁ (by omega)
    have hn : s.reg 31 ≠ word b 0 := by
      rw [h.count,List.length_cons]
      intro e
      have hne := congrArg Fin.val e
      rw [word_exact (by omega), word_exact (by omega)] at hne
      omega
    rw [List.length_cons,show 1+19*(gs.length+1)=
      1+(13+advance.length)+1+(1+19*gs.length) by simp [advance]; omega]
    exact ⟨t,.more hn (.seq he (block_exec _ _)) h₂,hc.append h₃⟩

/-- Capture the start of the fresh tape and its length for the consumer. -/
def launch (c : Codec F) (add mul : F → F → F) : Cmd :=
  .seq (block [.mov 6 20,.mov 7 31]) (.seq (stream c.symbols.length) (program c add mul))

theorem generate_run (c : Codec F) (add mul : F → F → F)
    {gs : List (Gate m)} {op : Bool} {p d : Triple}
    (hp : Pattern op d p gs) (h : Prep s pc op p d gs.length)
    (hl : Layout c m b) (lo : m*c.symbols.length ≤ pc)
    (fit : pc+4*gs.length ≤ 2^b) (span : (launch c add mul).span < 2^b) :
    ∃ t steps, RAM.run (compile (launch c add mul)) steps (word b 0) s = some t ∧
      steps ≤ 6+gs.length*(32+cost c) ∧ Loaded c t pc gs ∧
      ∀ (i : Fin b) (v : Values F m), Represents c s i v →
        Represents c t i (eval add mul gs v) := by
  let prep : List Op := [.mov 6 20,.mov 7 31]
  let u := execute prep s
  have hu : Prep u pc op p d gs.length :=
    ⟨h.ptr,h.opcode,h.left,h.right,h.dest,h.dx,h.dy,h.dz,h.count⟩
  obtain ⟨v,he,hw⟩ := stream_exec c hp hu fit
  have h₆ : v.reg 6 = word b pc := (Rows.saved he 6 rfl).trans h.ptr
  have h₇ : v.reg 7 = word b gs.length := (Rows.saved he 7 rfl).trans h.count
  obtain ⟨t,ht,hb,hf,hv⟩ := program_exec add mul gs hl hw.data lo fit h₆ h₇
  have hx : Exec (launch c add mul) s (2 + (1 + 19*gs.length + (1 + ticks c gs))) t :=
    .seq (block_exec _ _) (.seq he ht)
  refine ⟨t,_,hx.run_compile span,?_,?_,?_⟩
  · rw [Nat.mul_add gs.length 32]
    rw [Nat.mul_add gs.length 13] at hb
    omega
  · have heq : ∀ a : Word b, m*c.symbols.length ≤ a.val → t.mem a = v.mem a := hf
    have aux {zs : List (Gate m)} {a : ℕ} (hlo : m*c.symbols.length ≤ a)
        (hi : a+4*zs.length ≤ 2^b) (hh : Loaded c v a zs) : Loaded c t a zs := by
      induction zs generalizing a with
      | nil => trivial
      | cons g zs ih =>
        rw [List.length_cons] at hi
        obtain ⟨h₀,h₁,h₂,h₃,hz⟩ := hh
        have hm (i : ℕ) (h' : i < 4) :
            t.mem (word b (a+i)) = v.mem (word b (a+i)) := by
          apply heq
          rw [word_exact (by omega)]
          omega
        exact ⟨(hm 0 (by decide)).trans h₀,(hm 1 (by decide)).trans h₁,
          (hm 2 (by decide)).trans h₂,(hm 3 (by decide)).trans h₃,ih (by omega) (by omega) hz⟩
    exact aux lo fit hw.data
  · intro i ρ hρ
    apply hv
    intro w x hx' y
    unfold hit
    rw [hw.frame _ (Or.inl ((hl.bound w y).trans_le lo))]
    exact hρ w x hx' y

end WMI.Packed.Emit

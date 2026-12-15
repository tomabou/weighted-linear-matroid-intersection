import WMI.Machine

/-!
# Packed gates on the scalar Word-RAM

The symbol alphabet is a fixed, finite parameter. Use a one-hot plane per
symbol: at position i, plane x is set iff the symbol in lane i is x.
This costs a field-dependent constant number of words for b lanes.

Registers 0, 1, 2 are the base pointers of the left, right and output arrays
of planes; 3, 4, 5 are scratch. The output must not overlap either input.
The inputs can alias. Every primitive is a scalar instruction of WMI.RAM.
In particular no field operation, packed map or table oracle is primitive.
-/

namespace WMI.Packed
open WMI.RAM

variable {F : Type} {b : Nat}

/-- A finite alphabet with offsets relative to a base pointer. -/
structure Codec (F : Type) where
  symbols : List F
  all : ∀ x, x ∈ symbols
  index : F → Nat

def Codec.fin (q : Nat) : Codec (Fin q) :=
  ⟨List.finRange q, List.mem_finRange, Fin.val⟩

def slot (c : Codec F) (p : Word b) (x : F) : Word b :=
  Bin.eval .add p (word b (c.index x))

def hit (s : State b) (a : Word b) (i : Fin b) : Prop :=
  (s.mem a).val.testBit i.val = true

/-- Lane-local invariant. Unused bits do not need to be constrained. -/
def Enc (c : Codec F) (s : State b) (p : Word b) (i : Fin b) (v : F) : Prop :=
  ∀ x, hit s (slot c p x) i ↔ x = v

structure ABI (c : Codec F) (s : State b) (l r d : Word b) : Prop where
  ptrL : s.reg 0 = l
  ptrR : s.reg 1 = r
  ptrD : s.reg 2 = d
  uniq : ∀ x y, slot c d x = slot c d y → x = y
  sepL : ∀ x y, slot c l x ≠ slot c d y
  sepR : ∀ x y, slot c r x ≠ slot c d y

def clear (c : Codec F) (x : F) : List Op :=
  [.lit 3 0, .lit 4 (c.index x), .alu .add 4 2 4, .store 4 3]

def fire (c : Codec F) (f : F → F → F) (p : F × F) : List Op :=
  [.lit 3 (c.index p.1), .alu .add 3 0 3, .load 3 3,
   .lit 4 (c.index p.2), .alu .add 4 1 4, .load 4 4,
   .alu .band 3 3 4,
   .lit 4 (c.index (f p.1 p.2)), .alu .add 4 2 4,
   .load 5 4, .alu .bor 3 3 5, .store 4 3]

def table (c : Codec F) : List (F × F) :=
  c.symbols.flatMap fun x => c.symbols.map (fun y => (x, y))

def code (c : Codec F) (f : F → F → F) : List Op :=
  c.symbols.flatMap (clear c) ++ (table c).flatMap (fire c f)

theorem table_mem (c : Codec F) (x y : F) : (x, y) ∈ table c :=
  List.mem_flatMap.mpr ⟨x, c.all _, List.mem_map.mpr ⟨y, c.all _, rfl⟩⟩

private theorem count {α β : Type} (xs : List α) (g : α → List β) (n : Nat)
    (h : ∀ a, (g a).length = n) : (xs.flatMap g).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, h, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem code_length (c : Codec F) (f : F → F → F) :
    (code c f).length = c.symbols.length * 4 + c.symbols.length * c.symbols.length * 12 := by
  unfold code table
  rw [List.length_append, count _ (clear c) 4 (fun _ => rfl),
    count _ (fire c f) 12 (fun _ => rfl), 
    count c.symbols (fun x => c.symbols.map (fun y => (x, y))) c.symbols.length
      (fun _ => List.length_map _)]

variable {c : Codec F} {s : State b} {l r d : Word b}

private theorem clear_mem (x : F) (a : Word b) :
    (execute (clear c x) s).mem a =
      if a = slot c (s.reg 2) x then word b 0 else s.mem a := by
  rfl

private theorem fire_mem (f : F → F → F) (p : F × F) (a : Word b) :
    (execute (fire c f p) s).mem a =
      if a = slot c (s.reg 2) (f p.1 p.2)
      then Bin.eval .bor
             (Bin.eval .band (s.mem (slot c (s.reg 0) p.1)) (s.mem (slot c (s.reg 1) p.2)))
             (s.mem (slot c (s.reg 2) (f p.1 p.2)))
      else s.mem a := by
  rfl

private theorem ABI.clear' (hs : ABI c s l r d) (x : F) :
    ABI c (execute (clear c x) s) l r d :=
  ⟨hs.ptrL, hs.ptrR, hs.ptrD, hs.uniq, hs.sepL, hs.sepR⟩

private theorem ABI.fire' (hs : ABI c s l r d) (f : F → F → F) (p : F × F) :
    ABI c (execute (fire c f p) s) l r d :=
  ⟨hs.ptrL, hs.ptrR, hs.ptrD, hs.uniq, hs.sepL, hs.sepR⟩

private theorem fire_hit (hs : ABI c s l r d) (f : F → F → F)
    (u v : F) (i : Fin b) (hu : Enc c s l i u) (hv : Enc c s r i v)
    (p : F × F) (x : F) :
    hit (execute (fire c f p) s) (slot c d x) i ↔
      hit s (slot c d x) i ∨ (p = (u, v) ∧ x = f u v) := by
  have hu' := hu p.1
  have hv' := hv p.2
  unfold hit at *
  rw [fire_mem, hs.ptrL, hs.ptrR, hs.ptrD]
  have hiff : slot c d x = slot c d (f p.1 p.2) ↔ x = f p.1 p.2 :=
    ⟨hs.uniq _ _, by intro h; rw [h]⟩
  split
  · rename_i heq
    rw [hiff.mp heq]
    simp only [Bin.eval, word_val, Nat.testBit_mod_two_pow, decide_eq_true i.isLt,
      Bool.true_and, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
      hu', hv', Prod.ext_iff]
    grind
  · grind



/-- The output bank is the only memory the code is allowed to overwrite. -/
def Frame (c : Codec F) (s t : State b) (d : Word b) : Prop :=
  ∀ a, (∀ x, a ≠ slot c d x) → t.mem a = s.mem a

private theorem clear_frame (hs : ABI c s l r d) (x : F) :
    Frame c s (execute (clear c x) s) d := by
  intro a outside
  rw [clear_mem, hs.ptrD, ite_eq_right (outside _)]

private theorem fire_frame (hs : ABI c s l r d) (f : F → F → F) (p : F × F) :
    Frame c s (execute (fire c f p) s) d := by
  intro a outside
  rw [fire_mem, hs.ptrD, ite_eq_right (outside _)]

private theorem sweep {α : Type} (g : α → List Op)
    (step : ∀ (t : State b), ABI c t l r d → ∀ x,
      ABI c (execute (g x) t) l r d ∧ Frame c t (execute (g x) t) d)
    (xs : List α) (hs : ABI c s l r d) :
    ABI c (execute (xs.flatMap g) s) l r d ∧ Frame c s (execute (xs.flatMap g) s) d := by
  induction xs generalizing s with
  | nil => exact ⟨hs, fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons, execute_append]
    obtain ⟨h₁, hf₁⟩ := step s hs x
    obtain ⟨h₂, hf₂⟩ := ih h₁
    exact ⟨h₂, fun a h => (hf₂ a h).trans (hf₁ a h)⟩

private theorem Frame.enc {t : State b} (hf : Frame c s t d) (p : Word b)
    (hn : ∀ x y, slot c p x ≠ slot c d y) (i : Fin b) (v : F) (h : Enc c s p i v) :
    Enc c t p i v := by
  intro x
  unfold hit
  rw [hf _ (hn x)]
  exact h x

private theorem sweep_clear (xs : List F) (hs : ABI c s l r d)
    (x : F) (hx : x ∈ xs) :
    (execute (xs.flatMap (clear c)) s).mem (slot c d x) = word b 0 := by
  have aux : ∀ (ys : List F) (t : State b), ABI c t l r d →
      (x ∈ ys ∨ t.mem (slot c d x) = word b 0) →
      (execute (ys.flatMap (clear c)) t).mem (slot c d x) = word b 0 := by
    intro ys
    induction ys with
    | nil => intro t _ h; exact h.resolve_left (List.not_mem_nil)
    | cons y ys ih =>
      intro t ht h
      rw [List.flatMap_cons, execute_append]
      apply ih _ (ht.clear' y)
      rw [clear_mem, ht.ptrD]
      simp only [List.mem_cons] at h
      split
      · exact Or.inr rfl
      · grind
  exact aux xs s hs (Or.inl hx)

private theorem sweep_fire (f : F → F → F) (xs : List (F × F))
    (hs : ABI c s l r d) (u v : F) (i : Fin b)
    (hu : Enc c s l i u) (hv : Enc c s r i v) (x : F) :
    hit (execute (xs.flatMap (fire c f)) s) (slot c d x) i ↔
      hit s (slot c d x) i ∨ ((u, v) ∈ xs ∧ x = f u v) := by
  induction xs generalizing s with
  | nil => simp
  | cons p xs ih =>
    rw [List.flatMap_cons, execute_append]
    have hf := fire_frame hs f p
    rw [ih (hs.fire' f p) (hf.enc l hs.sepL i u hu) (hf.enc r hs.sepR i v hv),
        fire_hit hs f u v i hu hv p x, List.mem_cons]
    grind

/-- Correct in every active lane, on arbitrary dirty output and scratch.
The program (including its literals) does not depend on the machine width,
the chosen lane, the data or the numerical values of the base pointers. -/
theorem run (f : F → F → F) (hs : ABI c s l r d) :
    let t := execute (code c f) s
    Exec (block (code c f)) s (c.symbols.length * 4 + c.symbols.length * c.symbols.length * 12) t ∧
    ABI c t l r d ∧ Frame c s t d ∧
    ∀ (i : Fin b) (u v : F), Enc c s l i u → Enc c s r i v → Enc c t d i (f u v) := by
  refine ⟨?_, ?_⟩
  · rw [← code_length c f]
    exact block_exec _ _
  unfold code
  rw [execute_append]
  obtain ⟨h₁, hf₁⟩ :=
    sweep (clear c) (fun _ h x => ⟨h.clear' x, clear_frame h x⟩) c.symbols hs
  obtain ⟨h₂, hf₂⟩ :=
    sweep (fire c f) (fun _ h p => ⟨h.fire' f p, fire_frame h f p⟩) (table c) h₁
  refine ⟨h₂, fun a h => (hf₂ a h).trans (hf₁ a h), ?_⟩
  intro i u v hu hv x
  rw [sweep_fire f (table c) h₁ u v i (hf₁.enc l hs.sepL i u hu)
    (hf₁.enc r hs.sepR i v hv)]
  simp [hit, sweep_clear c.symbols hs x (c.all x), table_mem]

/-! ## Four-instruction specialization for the binary field -/

def bitCode (mul : Bool) : List Op :=
  [.load 3 0, .load 4 1, .alu (if mul then .band else .bxor) 3 3 4, .store 2 3]

/-- For GF(2) one plane per element is unnecessary. Addition is XOR,
multiplication is AND. Even in-place updates are valid for this specialization. -/
theorem bit_run (s : State b) (mul : Bool) :
    let t := execute (bitCode mul) s
    Exec (block (bitCode mul)) s 4 t ∧
    (∀ a, a ≠ s.reg 2 → t.mem a = s.mem a) ∧
    ∀ i : Fin b,
      (t.mem (s.reg 2)).val.testBit i.val =
        if mul then ((s.mem (s.reg 0)).val.testBit i.val &&
                     (s.mem (s.reg 1)).val.testBit i.val)
        else ((s.mem (s.reg 0)).val.testBit i.val ^^
                     (s.mem (s.reg 1)).val.testBit i.val) := by
  refine ⟨block_exec (bitCode mul) s, ?_, ?_⟩
  · intro a h
    exact State.write_ne _ _ h
  · intro i
    change ((if s.reg 2 = s.reg 2 then
      Bin.eval (if mul then .band else .bxor) (s.mem (s.reg 0)) (s.mem (s.reg 1))
      else s.mem (s.reg 2)).val.testBit i.val) = _
    cases mul <;> simp [Bin.eval, i.isLt]

/-- A concrete test on 8 binary lanes of both arithmetic instructions. -/
private def testStart : State 8 :=
  let s := State.start (fun _ => word 8 0)
  let s := (s.put 1 (word 8 1)).put 2 (word 8 2)
  (s.write (word 8 0) (word 8 0xAC)).write (word 8 1) (word 8 0xF1)

example : (execute (bitCode false) testStart).mem (word 8 2) = word 8 0x5D ∧
          (execute (bitCode true) testStart).mem (word 8 2) = word 8 0xA0 := by decide

/-- Control registers and any additional pointers are preserved. -/
theorem keep (c : Codec F) (f : F → F → F) (s : State b) (j : Reg) (hj : 5 < j.val) :
    (execute (code c f) s).reg j = s.reg j := by
  have h3 : j ≠ 3 := by rintro rfl; revert hj; decide
  have h4 : j ≠ 4 := by rintro rfl; revert hj; decide
  have h5 : j ≠ 5 := by rintro rfl; revert hj; decide
  have aux {α : Type} (xs : List α) (g : α → List Op)
      (step : ∀ x (t : State b), (execute (g x) t).reg j = t.reg j) (t : State b) :
      (execute (xs.flatMap g) t).reg j = t.reg j := by
    induction xs generalizing t with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, execute_append, ih, step]
  unfold code
  rw [execute_append, aux _ (fire c f) (by
    intro p t
    simp only [fire, execute_cons, execute_nil, Op.exec, State.write_reg, State.put_ne _ _ h3,
      State.put_ne _ _ h4, State.put_ne _ _ h5])]
  exact aux _ (clear c) (by
    intro p t
    simp only [clear, execute_cons, execute_nil, Op.exec, State.write_reg, State.put_ne _ _ h3,
      State.put_ne _ _ h4]) _

end WMI.Packed

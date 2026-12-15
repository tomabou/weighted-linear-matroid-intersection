import WMI.PackedMatrix

/-!
# Constructing a well-formed tape and packet image

The image specifies literal memory contents, not a unit-cost initialization
primitive. Its construction is independent of the target values, using only
the gate records and the declared input/literal tags. This proves that the
preconditions of the packet interpreter can be met for arbitrary input
matrices, away from address exhaustion.
-/
namespace WMI.Packed.Image
open WMI.RAM WMI.Packed.MatrixTape WMI.Packed.Tape
variable {F : Type} {q m b p k w n : ℕ}

def codec (e : F ≃ Fin q) : Codec F :=
  ⟨(List.finRange q).map e.symm,
   fun x => List.mem_map.mpr ⟨e x, List.mem_finRange _, e.symm_apply_apply _⟩,
   fun x => (e x).val⟩

@[simp] theorem codec_len (e : F ≃ Fin q) : (codec e).symbols.length = q := by
  simp [codec]

theorem layout (e : F ≃ Fin q) (fit : m*q ≤ 2^b) : Layout (codec e) m b :=
  ⟨by rwa [codec_len], fun _ _ hx => e.injective (Fin.ext hx),
    fun x => by rw [codec_len]; exact (e x).isLt⟩

def mask (f : Fin b → Bool) : Word b :=
  word b (BitVec.ofBoolListLE (List.ofFn f)).toNat

theorem mask_bit (f : Fin b → Bool) (i : Fin b) : (mask f).val.testBit i.val = f i := by
  simp only [mask, word_val, Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD, i.isLt]

def planes (e : F ≃ Fin q) (v : Fin b → Values F m) (x : Word b) : Word b :=
  if h : x.val / q < m then
    mask fun i => ((v i ⟨x.val / q,h⟩).map (fun a => (e a).val)) == some (x.val % q)
  else word b 0

theorem planes_at (e : F ≃ Fin q) (v : Fin b → Values F m)
    (hl : Layout (codec e) m b) (i : Fin b) (z : Fin m) (u : F)
    (hu : v i z = some u) (x : F) :
    (planes e v (slot (codec e) (base (codec e) b z) x)).val.testBit i.val = true ↔ x = u := by
  have hq : 0 < q := Nat.zero_lt_of_lt (e x).isLt
  let a := slot (codec e) (base (codec e) b z) x
  have he : a.val = z.val*q + (e x).val := by
    unfold a
    rw [hl.address, codec_len]
    rfl
  have hd : a.val / q = z.val := by
    rw [he, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (e x).isLt, Nat.zero_add]
  have hm : a.val % q = (e x).val := by
    rw [he, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e x).isLt]
  have hz : a.val / q < m := by rw [hd]; exact z.isLt
  change (planes e v a).val.testBit i.val = true ↔ x = u
  rw [planes, dite_eq_left hz, mask_bit]
  have hzz : (⟨a.val / q,hz⟩ : Fin m) = z := Fin.ext hd
  simp only [hzz, hu, hm, Option.map_some, beq_iff_eq, Option.some.injEq]
  exact ⟨fun h => (e.injective (Fin.ext h)).symm, by rintro rfl; rfl⟩

/-- Four consecutive words for each gate in order. -/
def serial (c : Codec F) (b : ℕ) : List (Gate m) → ℕ → Word b
  | [], _ => word b 0
  | g :: _, 0 => word b g.isMul.toNat
  | g :: _, 1 => base c b g.left
  | g :: _, 2 => base c b g.right
  | g :: _, 3 => base c b g.dst
  | _ :: gs, t+4 => serial c b gs t

private theorem serial_read (c : Codec F) (s : State b) (pc : ℕ) (gs : List (Gate m))
    (h : ∀ z < 4*gs.length, s.mem (word b (pc+z)) = serial c b gs z) :
    Loaded c s pc gs := by
  induction gs generalizing pc with
  | nil => trivial
  | cons g gs ih =>
    rw [List.length_cons] at h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      ih (pc+4) (fun z hz => by
        rw [show pc+4+z = pc+(z+4) by omega]
        exact h (z+4) (by omega))⟩

def start (e : F ≃ Fin q) (gs : List (Gate m)) (v : Fin b → Values F m) : State b :=
  let s : State b := State.start fun x =>
    if x.val < m*q then planes e v x else serial (codec e) b gs (x.val - m*q)
  (s.put 6 (word b (m*q))).put 7 (word b gs.length)

theorem start_loaded (e : F ≃ Fin q) (gs : List (Gate m)) (v : Fin b → Values F m)
    (fit : m*q + 4*gs.length ≤ 2^b) :
    Loaded (codec e) (start e gs v) (m*q) gs := by
  apply serial_read
  intro z hz
  simp [start, State.start, Nat.mod_eq_of_lt (show m*q+z < 2^b by omega)]

theorem start_inputs (e : F ≃ Fin q) (gs : List (Gate m)) (v : Fin b → Values F m)
    (fit : m*q + 4*gs.length ≤ 2^b) (i : Fin b) :
    Represents (codec e) (start e gs v) i (v i) := by
  intro z u hu x
  have hl : Layout (codec e) m b := layout e (by omega)
  have hb := hl.bound z x
  rw [codec_len] at hb
  unfold hit
  simp only [start, State.start, State.put_mem, ite_eq_left hb]
  exact planes_at e v hl i z u hu x

/-- The same fixed interpreter and an explicit starting memory for any
matrix pair, including incomplete final packets. This theorem starts with
the displayed image, not with raw input matrices. -/
theorem packet [Semiring F] (e : F ≃ Fin q) (C : Circuit F p k w m)
    (hc : C.Correct) (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin n) F)
    (off L : ℕ) (fit : m*q + 4*C.gates.length ≤ 2^b)
    (span : (program (codec e) (· + ·) (· * ·)).span < 2^b) :
    let s : State b := start e C.gates (fun i => C.init A (slice w B off L i))
    ∃ (t : State b) (steps : ℕ), RAM.run (compile (program (codec e) (· + ·) (· * ·)))
        steps (word b 0) s = some t ∧
      steps ≤ 3 + C.gates.length * (13 + (q*4 + q*q*12)) ∧
      ∀ (a : Fin p) (j : Fin w) (i : Fin b), i.val < L →
        Enc (codec e) t (base (codec e) b (C.output a j)) i
          (if h : column off L j i < n then (A * B) a ⟨column off L j i, h⟩ else 0) := by
  let v := fun i : Fin b => C.init A (slice w B off L i)
  obtain ⟨t,he,hb,_,hv⟩ := packet_run (codec e) C hc A B off L (layout e (by omega))
    (start_loaded e C.gates v fit) (by rw [codec_len]) fit rfl rfl span
    (fun i _ => start_inputs e C.gates v fit i)
  rw [cost, codec_len] at hb
  exact ⟨t,_,he,hb,hv⟩

end WMI.Packed.Image

import WMI.PackedSeeds
import WMI.PackedRows

/-!
# Right-hand operand from scalar rows to executed gates

A single compiled program packs each row of the right-hand matrix, loads
the tape cursor and length from two preserved registers, and executes the
arithmetic tape. The cost counts every scalar read, control instruction
and halt. The caller still has to supply constants, broadcast left entries
and a gate tape. Right-hand rows are one complete chunk-aligned packet;
a short final packet may be supplied with explicit zeros.
-/

namespace WMI.Packed.RowMajor
open WMI.RAM WMI.Packed.MatrixTape WMI.Packed.Tape

variable {F : Type} {q p k w a b m t src pc L n : ℕ}

def rightStart (a p k q : ℕ) := (a+q+p*k)*q

theorem stride_full (w q : ℕ) (hL : 0 < L) :
    Rows.stride (w*L) q L = w*q := by
  rw [Rows.stride, Rows.parts, show w*L+L-1 = L-1+w*L by omega,
    Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (show L-1 < L by omega), Nat.zero_add]

theorem slot_word (e : F ≃ Fin q) (x : F) (d : ℕ) :
    slot (Image.codec e) (word b d) x = word b (d+(e x).val) := by
  apply Fin.ext
  simp only [slot, Image.codec, Bin.eval, word_val, ← Nat.add_mod]

private theorem preserve {s u : State b} {d z y : ℕ} (e : F ≃ Fin q)
    (ho : Load.Outside s u (d*q) z) (hd : y < d) (hl : d*q ≤ 2^b)
    {l : Fin b} {v : F} (h : Enc (Image.codec e) s (word b (y*q)) l v) :
    Enc (Image.codec e) u (word b (y*q)) l v := by
  intro x
  have hb : y*q+(e x).val < d*q := Address.digit_lt hd (e x).isLt
  have hs : (slot (Image.codec e) (word b (y*q)) x).val < d*q := by
    rw [slot_word, word_exact (hb.trans_le hl)]
    exact hb
  unfold hit
  rw [ho _ (.inl hs)]
  exact h x

private theorem pass {c : Codec F} {gs : List (Gate m)} {s u : State b} {d z : ℕ}
    (ho : Load.Outside s u d z) (h : Loaded c s pc gs) (lo : d+z ≤ pc)
    (hi : pc + 4 * gs.length ≤ 2^b) : Loaded c u pc gs := by
  induction gs generalizing pc with
  | nil => trivial
  | cons g gs ih =>
    rw [List.length_cons] at hi
    have he (i : ℕ) (hi' : i < 4) :
        u.mem (word b (pc+i)) = s.mem (word b (pc+i)) := by
      apply ho
      rw [word_exact (show pc+i < 2^b by omega)]
      omega
    obtain ⟨h₀, h₁, h₂, h₃, htail⟩ := h
    exact ⟨(he 0 (by decide)).trans h₀, (he 1 (by decide)).trans h₁,
      (he 2 (by decide)).trans h₂, (he 3 (by decide)).trans h₃, ih htail (by omega) (by omega)⟩

variable [Semiring F]

def handoff : List Op := [.mov 6 24, .mov 7 25]

def rightProgram (e : F ≃ Fin q) : Cmd :=
  .seq Rows.table (.seq (block handoff) (Tape.program (Image.codec e) (· + ·) (· * ·)))

/-- The raw operand is a contiguous scalar matrix with k rows and w*L columns. -/
def Right (e : F ≃ Fin q) (s : State b) (src w L : ℕ) (B : Matrix (Fin k) (Fin (w*L)) F) :=
  ∀ u j, s.mem (word b (src+u.val*(w*L)+j.val)) = word b (e (B u j)).val

private theorem rightIndex (j : Fin w) (l : Fin b) (hl : l.val < L) :
    j.val*L+l.val < w*L := Address.digit_lt j.isLt hl

private theorem packedRight (e : F ≃ Fin q) (B : Matrix (Fin k) (Fin (w*L)) F)
    {s u : State b} (h : Right e s src w L B) (hq : q < 2^b) (hL : 0 < L)
    (bits : ∀ i < k, ∀ j < w*L, ∀ z < q,
        (u.mem (word b (rightStart a p k q+i*(w*q)+j/L*q+z))).val.testBit (j%L) = true ↔
          s.mem (word b (src+i*(w*L)+j)) = word b z)
    (l : Fin b) (hl : l.val < L) (i : Fin k) (j : Fin w) :
    Enc (Image.codec e) u (word b ((a+q+p*k+i.val*w+j.val)*q)) l
      ((slice w B 0 L l) i j) := by
  intro x
  have hj := rightIndex j l hl
  have hr := bits i.val i.isLt (j.val*L+l.val) hj (e x).val (e x).isLt
  have hd : (j.val*L+l.val)/L = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hl, Nat.zero_add]
  have hm : (j.val*L+l.val)%L = l.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  have hu := h i ⟨_,hj⟩
  have ha : (a+q+p*k+i.val*w+j.val)*q+(e x).val =
      rightStart a p k q+i.val*(w*q)+j.val*q+(e x).val := by
    unfold rightStart; ring
  rw [hd, hm] at hr
  rw [hit, slot_word, ha, hr, hu]
  simp only [slice, Matrix.of_apply, column, Nat.zero_add, dite_eq_left hj]
  constructor
  · intro he
    have hv := congrArg Fin.val he
    rw [word_exact ((e _).isLt.trans hq), word_exact ((e x).isLt.trans hq)] at hv
    exact (e.injective (Fin.ext hv)).symm
  · rintro rfl
    rfl

theorem right_exec (e : F ≃ Fin q)
    (C : Circuit F p k w (wires a q p k w t)) (hc : C.Correct)
    (hs : C.seed = seed e a t)
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin (w*L)) F)
    {s : State b}
    (hr : Rows.Ready s src (rightStart a p k q) (w*L) k q L)
    (hq : q < 2^b) (hl : 0 < L) (hL : L ≤ b)
    (hsrc : src+k*(w*L) ≤ rightStart a p k q) (hw : w*L < 2^b) (hk : k < 2^b)
    (hb : Right e s src w L B)
    (hlit : ∀ l : Fin b, l.val < L → ∀ x : F,
      Enc (Image.codec e) s (word b ((a + (e x).val)*q)) l x)
    (ha : ∀ l : Fin b, l.val < L → ∀ i u,
      Enc (Image.codec e) s (word b ((a+q+i.val*k+u.val)*q)) l (A i u))
    (ht : Loaded (Image.codec e) s pc C.gates)
    (lo : wires a q p k w t * q ≤ pc) (hi : pc + 4 * C.gates.length ≤ 2^b)
    (hp : s.reg 24 = word b pc) (hn : s.reg 25 = word b C.gates.length) :
    ∃ v, Exec (rightProgram e) s
      (Rows.ticks k (w*L) q L + (2 + (1 + Tape.ticks (Image.codec e) C.gates))) v ∧
      Preserves (Image.codec e) (wires a q p k w t) s v ∧
      ∀ (i : Fin p) (j : Fin w) (l : Fin b) (h : l.val < L),
        Enc (Image.codec e) v (base (Image.codec e) b (C.output i j)) l
          ((A * B) i ⟨_,rightIndex j l h⟩) := by
  have hfit : rightStart a p k q + k*(w*q) ≤ wires a q p k w t * q := by
    unfold rightStart wires span
    rw [← Nat.mul_assoc, ← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  have cap : rightStart a p k q + k*Rows.stride (w*L) q L ≤ 2^b := by
    rw [stride_full w q hl]; omega
  obtain ⟨u,hu,ho,bits⟩ := Rows.table_exec hr hq hl hL hsrc cap hw hk
  rw [stride_full w q hl] at cap ho bits
  let z := execute handoff u
  have hframe : Load.Outside s z (rightStart a p k q) (k*(w*q)) :=
    fun x hx => ho x hx
  have ht' := pass hframe ht (hfit.trans lo) hi
  have hp' : z.reg 6 = word b pc := (Rows.saved hu 24 (by decide)).trans hp
  have hn' : z.reg 7 = word b C.gates.length := (Rows.saved hu 25 (by decide)).trans hn
  have lo' : wires a q p k w t * (Image.codec e).symbols.length ≤ pc := by
    rwa [Image.codec_len]
  obtain ⟨v,he,_,hf,hv⟩ := program_exec (· + ·) (· * ·) C.gates
    (Image.layout e (by omega)) ht' lo' hi hp' hn'
  refine ⟨v,.seq hu (.seq (block_exec _ _) he),?_,?_⟩
  · intro y hy
    rw [hf _ hy]
    rw [Image.codec_len] at hy
    exact hframe y (.inr (hfit.trans hy))
  · intro i j l h
    have hbound : (a+q+p*k)*q ≤ 2^b := by unfold rightStart at cap; omega
    have hrep : Represents (Image.codec e) z l (C.init A (slice w B 0 L l)) := by
      apply represents e hs
      · exact fun x => preserve e hframe (by have := (e x).isLt; omega) hbound (hlit l h x)
      · intro u' v'
        have hv' := Address.digit_lt u'.isLt v'.isLt
        unfold Address.digit at hv'
        exact preserve e hframe (by omega) hbound (ha l h u' v')
      · exact packedRight e B hb hq hl bits l h
    have hout := hv l _ hrep _ _ (hc _ _ i j)
    rw [slice_mul] at hout
    simpa only [column, Nat.zero_add, dite_eq_left (rightIndex j l h)] using hout

/-- Full interpreter plus input packing, from the scalar RHS and the
stated initial registers, including the halt of the compiled program. -/
theorem right_run (e : F ≃ Fin q)
    (C : Circuit F p k w (wires a q p k w t)) (hc : C.Correct)
    (hs : C.seed = seed e a t)
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin (w*L)) F)
    {s : State b}
    (hr : Rows.Ready s src (rightStart a p k q) (w*L) k q L)
    (hq : q < 2^b) (hl : 0 < L) (hL : L ≤ b)
    (hsrc : src+k*(w*L) ≤ rightStart a p k q) (hw : w*L < 2^b) (hk : k < 2^b)
    (hb : Right e s src w L B)
    (hlit : ∀ l : Fin b, l.val < L → ∀ x : F,
      Enc (Image.codec e) s (word b ((a + (e x).val)*q)) l x)
    (ha : ∀ l : Fin b, l.val < L → ∀ i u,
      Enc (Image.codec e) s (word b ((a+q+i.val*k+u.val)*q)) l (A i u))
    (ht : Loaded (Image.codec e) s pc C.gates)
    (lo : wires a q p k w t * q ≤ pc) (hi : pc + 4 * C.gates.length ≤ 2^b)
    (hp : s.reg 24 = word b pc) (hn : s.reg 25 = word b C.gates.length)
    (hspan : (rightProgram e).span < 2^b) (hwpos : 0 < w) (hg : C.gates.length ≤ t) :

    ∃ v steps, RAM.run (compile (rightProgram e)) steps (word b 0) s = some v ∧
      steps ≤ 6 + k*(w*L)*(20+q*20) + t*(13+q*4+q*q*12) ∧
      Preserves (Image.codec e) (wires a q p k w t) s v ∧
      ∀ (i : Fin p) (j : Fin w) (l : Fin b) (h : l.val < L),
        Enc (Image.codec e) v (base (Image.codec e) b (C.output i j)) l
          ((A * B) i ⟨_,rightIndex j l h⟩) := by
  obtain ⟨v,hv,hf,hout⟩ := right_exec e C hc hs A B hr hq hl hL hsrc hw hk hb hlit ha ht lo hi hp hn
  refine ⟨v,_,hv.run_compile hspan,?_,hf,hout⟩
  have h₁ := Rows.ticks_le (rows := k) (q := q) hl (Nat.mul_pos hwpos hl)
  have h₂ := Tape.ticks_bound (c := Image.codec e) C.gates
  rw [Tape.cost, Image.codec_len, ← Nat.add_assoc] at h₂
  have h₃ := Nat.mul_le_mul_right (13+q*4+q*q*12) hg
  omega

end WMI.Packed.RowMajor

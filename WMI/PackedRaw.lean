import WMI.PackedBroadcast

/-!
# One flat execution from both scalar operands and the supplied gate tape

The literal and matrix wire banks may contain arbitrary junk before the
call. Registers 11–17 give the RHS packing parameters (Rows.Ready), 24–25
the tape and gate count, and 26–28 the LHS address, number of entries and
constant-bank address. All memory, including the tape, shares one address
space. No bound on generating the gate tape is inferred here.
-/
namespace WMI.Packed.RowMajor
open WMI.RAM WMI.Packed.MatrixTape WMI.Packed.Tape

variable {F : Type} {q p k w a b m t src lhs pc L : ℕ}

private theorem transfer {c : Codec F} {gs : List (Gate m)} {s u : State b} {d z : ℕ}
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

def rawProgram [Semiring F] (e : F ≃ Fin q) : Cmd :=
  .seq (Broadcast.prepare q) (rightProgram e)

theorem chunkIndex (j : Fin w) (l : Fin b) (hl : l.val < L) :
    j.val*L+l.val < w*L := Address.digit_lt j.isLt hl

theorem raw_exec [Semiring F] (e : F ≃ Fin q)
    (C : Circuit F p k w (wires a q p k w t)) (hc : C.Correct)
    (hs : C.seed = seed e a t)
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin (w*L)) F)
    {s : State b}
    (hr : Rows.Ready s src (rightStart a p k q) (w*L) k q L)
    (hq : q < 2^b) (hl : 0 < L) (hL : L ≤ b)
    (hsrc : src+k*(w*L) ≤ a*q) (hw : w*L < 2^b) (hk : k < 2^b)
    (hb : Right e s src w L B)
    (hraw : Broadcast.Raw e s lhs A)
    (hi' : s.reg 26 = word b lhs) (hn' : s.reg 27 = word b (p*k))
    (hout : s.reg 28 = word b (a*q)) (hlhs : lhs+p*k ≤ a*q) (hm : p*k < 2^b)
    (ht : Loaded (Image.codec e) s pc C.gates)
    (lo : wires a q p k w t * q ≤ pc) (hi : pc + 4 * C.gates.length ≤ 2^b)
    (hp : s.reg 24 = word b pc) (hn : s.reg 25 = word b C.gates.length) :
    ∃ v, Exec (rawProgram e) s
      (Broadcast.time q (p*k) +
        (Rows.ticks k (w*L) q L + (2 + (1 + Tape.ticks (Image.codec e) C.gates)))) v ∧
      Preserves (Image.codec e) (wires a q p k w t) s v ∧
      ∀ (i : Fin p) (j : Fin w) (l : Fin b) (h : l.val < L),
        Enc (Image.codec e) v (base (Image.codec e) b (C.output i j)) l
          ((A * B) i ⟨_,chunkIndex j l h⟩) := by
  have hd : rightStart a p k q ≤ wires a q p k w t * q := by
    unfold rightStart wires span
    apply Nat.mul_le_mul_right
    omega
  have heq : a*q+(q*q+p*k*q) = rightStart a p k q := by unfold rightStart; ring
  obtain ⟨u,hu,ho,hlit,ha⟩ :=
    Broadcast.prepare_exec e A hraw hi' hn' hout hlhs hq hm (by omega)
  have hr' : Rows.Ready u src (rightStart a p k q) (w*L) k q L :=
    ⟨(Rows.saved hu 11 rfl).trans hr.ptr, (Rows.saved hu 12 rfl).trans hr.out,
      (Rows.saved hu 13 rfl).trans hr.width, (Rows.saved hu 14 rfl).trans hr.alphabet,
      (Rows.saved hu 15 rfl).trans hr.count, (Rows.saved hu 16 rfl).trans hr.one,
      (Rows.saved hu 17 rfl).trans hr.lanes⟩
  have hb' : Right e u src w L B := by
    intro i j
    have hj : i.val*(w*L)+j.val < k*(w*L) := Address.digit_lt i.isLt j.isLt
    have hx : (word b (src+i.val*(w*L)+j.val)).val = src+i.val*(w*L)+j.val :=
      word_exact (by omega)
    rw [ho _ (by omega)]
    exact hb i j
  have ht' := transfer ho ht (by omega) hi
  obtain ⟨v,hv,hf,h⟩ := right_exec e C hc hs A B hr' hq hl hL (by omega) hw hk hb'
    (fun l _ => hlit l) (fun l _ => ha l) ht' lo hi
    ((Rows.saved hu 24 rfl).trans hp) ((Rows.saved hu 25 rfl).trans hn)
  refine ⟨v, .seq hu hv, ?_, h⟩
  intro x hx
  rw [hf x hx]
  rw [Image.codec_len] at hx
  exact ho _ (by omega)

/-- The charged call includes both scalar input conversions and the final
halt. The parameter t bounds the number of arithmetic gates, not the cost
of generating them. -/
theorem raw_run [Semiring F] (e : F ≃ Fin q)
    (C : Circuit F p k w (wires a q p k w t)) (hc : C.Correct)
    (hs : C.seed = seed e a t)
    (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin (w*L)) F)
    {s : State b}
    (hr : Rows.Ready s src (rightStart a p k q) (w*L) k q L)
    (hq : q < 2^b) (hl : 0 < L) (hL : L ≤ b)
    (hsrc : src+k*(w*L) ≤ a*q) (hw : w*L < 2^b) (hk : k < 2^b)
    (hb : Right e s src w L B)
    (hraw : Broadcast.Raw e s lhs A)
    (hi' : s.reg 26 = word b lhs) (hn' : s.reg 27 = word b (p*k))
    (hout : s.reg 28 = word b (a*q)) (hlhs : lhs+p*k ≤ a*q) (hm : p*k < 2^b)
    (ht : Loaded (Image.codec e) s pc C.gates)
    (lo : wires a q p k w t * q ≤ pc) (hi : pc + 4 * C.gates.length ≤ 2^b)
    (hp : s.reg 24 = word b pc) (hn : s.reg 25 = word b C.gates.length)
    (hspan : (rawProgram e).span < 2^b) (hwpos : 0 < w) (hg : C.gates.length ≤ t) :
    ∃ v steps, RAM.run (compile (rawProgram e)) steps (word b 0) s = some v ∧
      steps ≤ 15 + (q+p*k)*(8+8*q) + k*(w*L)*(20+q*20) + t*(13+q*4+q*q*12) ∧
      Preserves (Image.codec e) (wires a q p k w t) s v ∧
      ∀ (i : Fin p) (j : Fin w) (l : Fin b) (h : l.val < L),
        Enc (Image.codec e) v (base (Image.codec e) b (C.output i j)) l
          ((A * B) i ⟨_,chunkIndex j l h⟩) := by
  obtain ⟨v,hv,hf,h⟩ := raw_exec e C hc hs A B hr hq hl hL hsrc hw hk hb hraw hi'
    hn' hout hlhs hm ht lo hi hp hn
  refine ⟨v,_,hv.run_compile hspan,?_,hf,h⟩
  have h₁ := Rows.ticks_le (rows := k) (q := q) hl (Nat.mul_pos hwpos hl)
  have h₂ := Tape.ticks_bound (c := Image.codec e) C.gates
  rw [Tape.cost, Image.codec_len, ← Nat.add_assoc] at h₂
  have h₃ := Nat.mul_le_mul_right (13+q*4+q*q*12) hg
  unfold Broadcast.time Broadcast.ticks
  rw [Nat.add_mul q (p*k)]
  omega

end WMI.Packed.RowMajor

import WMI.PackedRaw
import WMI.Cold

/-!
# Scalar rectangular multiplication with a six-word header

This is a kernel ABI, not the original matroid input. A zero-register
machine receives the dimensions p,k,w, lane count L, scratch-wire budget
t, gate count, both scalar row-major operands, and a serialized gate
tape. All operand addresses, data cursors and loop bounds are computed
by the machine. The shape-dependent tape is still supplied, not generated.
-/

namespace WMI.Packed.Packet
open WMI.RAM WMI.Contract WMI.Packed.MatrixTape WMI.Packed.Tape WMI.Packed.RowMajor

variable {F : Type} {q b p k w t L m : ℕ}

def prefixSize (p k w L : ℕ) := 6 + p*k + k*(w*L)
abbrev cap (p k w L q t : ℕ) := wires (prefixSize p k w L) q p k w t

def header (q : ℕ) : List Op :=
  [.lit 40 0,.load 41 40,.lit 40 1,.load 15 40,.lit 40 2,.load 42 40,
   .lit 40 3,.load 17 40,.lit 40 4,.load 43 40,.lit 40 5,.load 25 40,
   .lit 14 q,.lit 16 1,.lit 26 6,.alu .mul 27 41 15,.alu .add 11 26 27,
   .alu .mul 13 42 17,.alu .mul 44 15 13,.alu .add 45 11 44,
   .alu .mul 28 45 14,.alu .add 46 45 14,.alu .add 46 46 27,
   .alu .mul 12 46 14,.alu .mul 47 15 42,.alu .add 46 46 47,
   .alu .add 46 46 43,.alu .mul 24 46 14]

def raw (e : F ≃ Fin q) (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin (w*L)) F) (t g : ℕ) :=
  [p,k,w,L,t,g] ++ matrixWords e A ++ matrixWords e B

theorem raw_size (e : F ≃ Fin q) (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin (w*L)) F) (t g : ℕ) :
    (raw e A B t g).length = prefixSize p k w L := by
  simp [raw,Cold.matrix_length,prefixSize]
  omega

def init (e : F ≃ Fin q) (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin (w*L)) F)
    (C : Circuit F p k w (cap p k w L q t)) : State b :=
  State.start fun x =>
    if x.val < cap p k w L q t * q then
      (initial (raw e A B t C.gates.length)).mem x
    else Image.serial (Image.codec e) b C.gates (x.val - cap p k w L q t * q)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

private theorem reads (e : F ≃ Fin q) (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin (w*L)) F)
    (C : Circuit F p k w (cap p k w L q t))
    (h : prefixSize p k w L ≤ cap p k w L q t * q)
    (hi : cap p k w L q t * q ≤ 2^b)
    {j z : ℕ} (hj : (raw e A B t C.gates.length)[j]? = some z) :
    (init e A B C).mem (word b j) = word b z := by
  have h₀ := (List.getElem?_eq_some_iff.mp hj).choose
  rw [raw_size] at h₀
  have h₁ := h₀.trans_le h
  simp only [init,State.start,word_exact (h₁.trans_le hi),ite_eq_left h₁,
    initial,hj,Option.getD_some]

variable {s : State b}

structure Args (s : State b) (p k w L q t g : ℕ) : Prop where
  rhs : Rows.Ready s (6+p*k) (rightStart (prefixSize p k w L) p k q) (w*L) k q L
  lhs : s.reg 26 = word b 6
  count : s.reg 27 = word b (p*k)
  dst : s.reg 28 = word b (prefixSize p k w L * q)
  cursor : s.reg 24 = word b (cap p k w L q t * q)
  gates : s.reg 25 = word b g

theorem setup (e : F ≃ Fin q) (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin (w*L)) F)
    (C : Circuit F p k w (cap p k w L q t))
    (h : prefixSize p k w L ≤ cap p k w L q t * q)
    (hi : cap p k w L q t * q ≤ 2^b) :
    let s := init (b := b) e A B C
    Args (execute (header q) s) p k w L q t C.gates.length ∧
      (execute (header q) s).mem = s.mem := by
  intro s
  have h₀ : s.mem (word b 0) = word b p := reads e A B C h hi rfl
  have h₁ : s.mem (word b 1) = word b k := reads e A B C h hi rfl
  have h₂ : s.mem (word b 2) = word b w := reads e A B C h hi rfl
  have h₃ : s.mem (word b 3) = word b L := reads e A B C h hi rfl
  have h₄ : s.mem (word b 4) = word b t := reads e A B C h hi rfl
  have h₅ : s.mem (word b 5) = word b C.gates.length := reads e A B C h hi rfl
  let v := execute (header q) s
  have hpk : v.reg 27 = word b (p*k) := by
    change Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)) = _
    rw [h₀,h₁,mul]
  have hs : v.reg 11 = word b (6+p*k) := by
    change Bin.eval .add (word b 6) (v.reg 27) = _
    rw [hpk,add]
  have hw : v.reg 13 = word b (w*L) := by
    change Bin.eval .mul (s.mem (word b 2)) (s.mem (word b 3)) = _
    rw [h₂,h₃,mul]
  have hp : v.reg 45 = word b (prefixSize p k w L) := by
    change Bin.eval .add (v.reg 11) (Bin.eval .mul (s.mem (word b 1)) (v.reg 13)) = _
    rw [hs,h₁,hw,mul,add]
    rfl
  have hr : v.reg 12 = word b (rightStart (prefixSize p k w L) p k q) := by
    change Bin.eval .mul (Bin.eval .add (Bin.eval .add (v.reg 45) (word b q)) (v.reg 27))
      (word b q) = _
    rw [hp,hpk,add,add,mul]
    rfl
  have hdst : v.reg 28 = word b (prefixSize p k w L * q) := by
    change Bin.eval .mul (v.reg 45) (word b q) = _
    rw [hp,mul]
  have hc : v.reg 24 = word b (cap p k w L q t * q) := by
    change Bin.eval .mul
      (Bin.eval .add (Bin.eval .add
        (Bin.eval .add (Bin.eval .add (v.reg 45) (word b q)) (v.reg 27))
        (Bin.eval .mul (s.mem (word b 1)) (s.mem (word b 2)))) (s.mem (word b 4)))
      (word b q) = _
    rw [hp,hpk,h₁,h₂,h₄,mul,add,add,add,add,mul]
    simp [cap,wires,span,Nat.add_assoc]
  exact ⟨⟨⟨hs,hr,hw,rfl,h₁,rfl,h₃⟩,rfl,hpk,hdst,hc,h₅⟩,rfl⟩

private theorem loaded {c : Codec F} {gs : List (Gate m)} {pc : ℕ}
    (h : ∀ z < 4*gs.length, s.mem (word b (pc+z)) = Image.serial c b gs z) :
    Loaded c s pc gs := by
  induction gs generalizing pc with
  | nil => trivial
  | cons g gs ih =>
    rw [List.length_cons] at h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      ih (pc := pc+4) (fun z hz => by
        rw [show pc+4+z = pc+(z+4) by omega]
        exact h (z+4) (by omega))⟩

theorem data (e : F ≃ Fin q) (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin (w*L)) F)
    (C : Circuit F p k w (cap p k w L q t))
    (h : prefixSize p k w L ≤ cap p k w L q t * q)
    (hi : cap p k w L q t * q + 4 * C.gates.length ≤ 2^b)
    (hu : s.mem = (init e A B C).mem) :
    Broadcast.Raw e s 6 A ∧ Right e s (6+p*k) w L B ∧
      Loaded (Image.codec e) s (cap p k w L q t * q) C.gates := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [hu]
    apply reads e A B C h (by omega)
    have hh : i.val*k+j.val < p*k := Address.digit_lt i.isLt j.isLt
    rw [raw, List.getElem?_append_left (by
      rw [List.length_append,Cold.matrix_length]
      simp only [List.length_cons,List.length_nil]; omega),
      List.getElem?_append_right (by simp)]
    change (matrixWords e A)[6+(i.val*k+j.val)-6]? = _
    rw [Nat.add_sub_cancel_left]
    exact Cold.matrix_cell e A i j
  · intro i j
    rw [hu]
    apply reads e A B C h (by omega)
    rw [raw, List.getElem?_append_right (by
      rw [List.length_append,Cold.matrix_length]
      simp only [List.length_cons,List.length_nil]; omega),
      List.length_append,Cold.matrix_length]
    change (matrixWords e B)[6+p*k+i.val*(w*L)+j.val-(6+p*k)]? = _
    rw [Nat.add_assoc (6+p*k),Nat.add_sub_cancel_left]
    exact Cold.matrix_cell e B i j
  · apply loaded
    intro z hz
    rw [hu]
    have hx : cap p k w L q t * q + z < 2^b := by omega
    simp only [init,State.start,word_exact hx, Nat.not_lt_of_ge (Nat.le_add_right _ _),
      ↓reduceIte,Nat.add_sub_cancel_left]

def kernel [Semiring F] (e : F ≃ Fin q) := Cmd.seq (block (header q)) (rawProgram e)

/-- A fixed zero-register program on a literal memory image with *only*
header, two scalar matrices, zero workspace, and the gate tape. -/
theorem packet_run [Semiring F] (e : F ≃ Fin q) (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin (w*L)) F)
    (C : Circuit F p k w (cap p k w L q t)) (hc : C.Correct)
    (hs : C.seed = seed e (prefixSize p k w L) t) (hg : C.gates.length ≤ t)
    (hq : 0 < q) (hk : 0 < k) (hw : 0 < w) (hl : 0 < L) (hL : L ≤ b)
    (hfit : cap p k w L q t * q + 4*C.gates.length < 2^b)
    (hspan : (kernel e).span < 2^b) :
    ∃ v steps, RAM.run (compile (kernel e)) steps (word b 0) (init e A B C) = some v ∧
      steps ≤ 43 + (q+p*k)*(8+8*q) + k*(w*L)*(20+q*20) + t*(13+q*4+q*q*12) ∧
      ∀ (i : Fin p) (j : Fin w) (l : Fin b) (h : l.val < L),
        Enc (Image.codec e) v (base (Image.codec e) b (C.output i j)) l
          ((A * B) i ⟨_,chunkIndex j l h⟩) := by
  have hlower (n : ℕ) : n ≤ n*q := by simpa using Nat.mul_le_mul_left n hq
  have hc' := hlower (cap p k w L q t)
  have hp : prefixSize p k w L ≤ cap p k w L q t * q := by unfold cap wires at *; omega
  have hq' : q < 2^b := by unfold cap wires span at *; omega
  have hs' := hlower (prefixSize p k w L)
  have hsize : k*(w*L) < 2^b := by unfold prefixSize at hp; omega
  have hkw : w*L < 2^b := lt_of_le_of_lt
    (by simpa using Nat.mul_le_mul_right (w*L) hk) hsize
  have hk' : k < 2^b := lt_of_le_of_lt
    (by simpa using Nat.mul_le_mul_left k (Nat.mul_pos hw hl)) hsize
  have hm : p*k < 2^b := by unfold prefixSize at hp; omega
  obtain ⟨hr,he⟩ := setup (b := b) e A B C hp (by omega)
  obtain ⟨ha,hb,ht⟩ := data e A B C hp hfit.le he
  obtain ⟨v,hv,_,hout⟩ := raw_exec e C hc hs A B hr.rhs hq' hl hL hs' hkw hk' hb ha
    hr.lhs hr.count hr.dst (by unfold prefixSize at hs'; exact (Nat.le_add_right _ _).trans hs')
    hm ht le_rfl hfit.le hr.cursor hr.gates
  have h := Exec.seq (block_exec (header q) _) hv
  refine ⟨v,_,h.run_compile hspan,?_,hout⟩
  have h₁ := Rows.ticks_le (rows := k) (q := q) hl (Nat.mul_pos hw hl)
  have h₂ := Tape.ticks_bound (c := Image.codec e) C.gates
  rw [Tape.cost, Image.codec_len, ← Nat.add_assoc] at h₂
  have h₃ := Nat.mul_le_mul_right (13+q*4+q*q*12) hg
  unfold Broadcast.time Broadcast.ticks
  rw [Nat.add_mul q (p*k),show (header q).length = 28 by rfl]
  omega

end WMI.Packed.Packet

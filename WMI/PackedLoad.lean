import WMI.PackedImage

/-!
# Cold scalar symbols to one-hot planes on the flat RAM

r0 = source address, r1 = contiguous symbol count, r2 = destination
address, r3 = alphabet size. Data are scalar words, one symbol per word.
The field encoding is 0,…,q−1. This fixed loop writes one word per plane,
zeros all unused bits and preserves the rest of memory. It is for cold
input packing, not for repeated in-epoch transpositions.
-/

namespace WMI.Packed.Load
open WMI.RAM WMI.Packed.Image WMI.Packed.Tape

variable {b pos len src dst count first : ℕ} {s t : State b}

def read : List Op :=
  [.load 10 7, .alu .eq 10 10 4, .alu .shl 10 10 6, .alu .bor 9 9 10,
   .alu .add 6 6 5, .alu .add 7 7 5, .alu .sub 8 8 5]

def setup : List Op :=
  [.lit 6 0, .mov 7 0, .mov 8 1, .lit 9 0]

def finish : List Op :=
  [.store 2 9, .alu .add 2 2 5, .alu .add 4 4 5, .alu .sub 3 3 5]

def body : Cmd :=
  .seq (block setup) (.seq (.loop 8 (block read)) (block finish))

def init : List Op := [.lit 4 0, .lit 5 1]
def packer : Cmd := .seq (block init) (.loop 3 body)

private theorem inc (n : ℕ) :
    Bin.eval .add (word b n) (word b 1) = word b (n+1) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem dec {n : ℕ} (h : n+1 < 2^b) :
    Bin.eval .sub (word b (n+1)) (word b 1) = word b n := by
  rw [Bin.eval, word_exact h, word_exact (show 1 < 2^b by omega)]
  apply Fin.ext
  rw [word_val, word_val, show n + 1 + 2^b - 1 = n + 2^b by omega, Nat.add_mod_right]

private theorem nz {n : ℕ} (h : n+1 < 2^b) : word b (n+1) ≠ word b 0 := by
  intro he
  have hh := congrArg Fin.val he
  rw [word_exact h, word_exact (show 0 < 2^b by omega)] at hh
  omega

private theorem bit (v x y : Word b) (hj : pos < b) (i : Fin b) :
    (Bin.eval .bor v (Bin.eval .shl (Bin.eval .eq x y) (word b pos))).val.testBit i.val = true ↔
    v.val.testBit i.val = true ∨ (pos = i.val ∧ x = y) := by
  have hp := Nat.lt_two_pow_self (n := b)
  have hb : 1 < 2^b := by omega
  rw [Bin.eval, Bin.eval, word_exact (show pos < 2^b by omega), ite_eq_left hj, Bin.eval]
  by_cases h : x = y
  · rw [ite_eq_left (congrArg Fin.val h), word_exact hb, Nat.shiftLeft_eq, Nat.one_mul]
    simp [h, Nat.testBit_two_pow, i.isLt]
  · simp [show x.val ≠ y.val from fun e => h (Fin.ext e), h]

private def Fixed (s t : State b) : Prop :=
  ∀ j : Reg, j.val < 6 → t.reg j = s.reg j

private theorem read_fixed (s : State b) : Fixed s (execute read s) := by
  intro j hj
  have ne (i : Reg) (h : 6 ≤ i.val) : j ≠ i := by rintro rfl; omega
  simp only [read, execute_cons, execute_nil, Op.exec, State.put_ne _ _ (ne 6 (by decide)),
      State.put_ne _ _ (ne 7 (by decide)), State.put_ne _ _ (ne 8 (by decide)),
      State.put_ne _ _ (ne 9 (by decide)), State.put_ne _ _ (ne 10 (by decide))]

private theorem scan (h : pos+len ≤ b)
    (hone : s.reg 5 = word b 1) (hp : s.reg 6 = word b pos)
    (hs : s.reg 7 = word b src) (hn : s.reg 8 = word b len) :
    ∃ t, Exec (.loop 8 (block read)) s (1+9*len) t ∧ Fixed s t ∧ t.mem = s.mem ∧
      ∀ i : Fin b, (t.reg 9).val.testBit i.val = true ↔
        (s.reg 9).val.testBit i.val = true ∨
        (pos ≤ i.val ∧ i.val < pos+len ∧ s.mem (word b (src+(i.val-pos))) = s.reg 4) := by
  induction len generalizing s src pos with
  | zero =>
    refine ⟨s,.stop hn,fun _ _ => rfl,rfl,?_⟩
    intro i
    have : ¬(pos ≤ i.val ∧ i.val < pos+0) := by omega
    grind
  | succ len ih =>
    let u := execute read s
    have hlen : len+1 < 2^b := by have := Nat.lt_two_pow_self (n := b); omega
    have h₆ : u.reg 6 = word b (pos+1) := by
      change Bin.eval .add (s.reg 6) (s.reg 5) = _
      rw [hp, hone, inc]
    have h₇ : u.reg 7 = word b (src+1) := by
      change Bin.eval .add (s.reg 7) (s.reg 5) = _
      rw [hs, hone, inc]
    have h₈ : u.reg 8 = word b len := by
      change Bin.eval .sub (s.reg 8) (s.reg 5) = _
      rw [hn, hone, dec hlen]
    obtain ⟨t,hex,hf,hm,hi⟩ := ih (s := u) (pos := pos+1) (src := src+1) (by omega) hone h₆ h₇ h₈
    rw [show 1+9*(len+1) = 1 + read.length + 1 + (1+9*len) by simp [read]; omega]
    refine ⟨t,.more (hn ▸ nz hlen) (block_exec _ _) hex,
      fun j hj => (hf j hj).trans (read_fixed s j hj),hm,?_⟩
    intro i
    have hbit : (u.reg 9).val.testBit i.val = true ↔
        (s.reg 9).val.testBit i.val = true ∨ (pos = i.val ∧ s.mem (word b src) = s.reg 4) := by
      change (Bin.eval .bor (s.reg 9) (Bin.eval .shl
        (Bin.eval .eq (s.mem (s.reg 7)) (s.reg 4)) (s.reg 6))).val.testBit i.val = true ↔ _
      rw [hp, hs, bit _ _ _ (by omega)]
    rw [hi, hbit]
    have hm' : u.mem = s.mem := rfl
    have hf' : u.reg 4 = s.reg 4 := rfl
    rw [hm', hf']
    by_cases e : pos < i.val
    · rw [show src+1+(i.val-(pos+1)) = src+(i.val-pos) by omega]
      grind
    · rw [show i.val-pos = 0 by omega, Nat.add_zero]
      grind


structure Ready (s : State b) (src len dst first count : ℕ) : Prop where
  srcReg : s.reg 0 = word b src
  lenReg : s.reg 1 = word b len
  dstReg : s.reg 2 = word b dst
  todo : s.reg 3 = word b count
  digit : s.reg 4 = word b first
  one : s.reg 5 = word b 1

def Outside (s t : State b) (dst count : ℕ) : Prop :=
  ∀ a : Word b, a.val < dst ∨ dst+count ≤ a.val → t.mem a = s.mem a

private theorem one (hs : Ready s src len dst first (count+1)) (hl : len ≤ b)
    (hc : count+1 < 2^b) (hd : dst < 2^b) :
    ∃ u, Exec body s (9+9*len) u ∧ Ready u src len (dst+1) (first+1) count ∧
      Outside s u dst 1 ∧
      ∀ i : Fin b, (u.mem (word b dst)).val.testBit i.val = true ↔
        i.val < len ∧ s.mem (word b (src+i.val)) = word b first := by
  let t := execute setup s
  obtain ⟨v,hex,hf,hm,hv⟩ := scan (s := t) (pos := 0) (src := src) (len := len)
    (by omega) hs.one rfl hs.srcReg hs.lenReg
  have h₀ : v.reg 0 = word b src := (hf 0 (by decide)).trans hs.srcReg
  have h₁ : v.reg 1 = word b len := (hf 1 (by decide)).trans hs.lenReg
  have h₂ : v.reg 2 = word b dst := (hf 2 (by decide)).trans hs.dstReg
  have h₃ : v.reg 3 = word b (count+1) := (hf 3 (by decide)).trans hs.todo
  have h₄ : v.reg 4 = word b first := (hf 4 (by decide)).trans hs.digit
  have h₅ : v.reg 5 = word b 1 := (hf 5 (by decide)).trans hs.one
  let u := execute finish v
  have mem : u.mem = (s.write (word b dst) (v.reg 9)).mem := by
    change (v.write (v.reg 2) (v.reg 9)).mem = _
    rw [h₂]
    unfold State.write
    simp only [hm]
    rfl
  rw [show 9+9*len = setup.length + ((1+9*len)+finish.length) by
    simp [setup, finish]; omega]
  refine ⟨u, .seq (block_exec _ _) (.seq hex (block_exec _ _)),
    ⟨h₀,h₁,?_,?_,?_,h₅⟩, ?_, ?_⟩
  · change Bin.eval .add (v.reg 2) (v.reg 5) = _
    rw [h₂,h₅,inc]
  · change Bin.eval .sub (v.reg 3) (v.reg 5) = _
    rw [h₃,h₅,dec hc]
  · change Bin.eval .add (v.reg 4) (v.reg 5) = _
    rw [h₄,h₅,inc]
  · intro a ha
    rw [mem, State.write_ne]
    intro e
    rw [e,word_exact hd] at ha
    omega
  · intro i
    rw [mem, State.write_eq, hv]
    have hz : t.reg 9 = word b 0 := rfl
    have h : t.reg 4 = word b first := hs.digit
    have hm' : t.mem = s.mem := rfl
    simp [hz, h, hm']

private theorem rows (hs : Ready s src len dst first count) (hl : len ≤ b)
    (hc : count < 2^b) (hsrc : src+len ≤ dst ∨ dst+count ≤ src) (hfit : src+len ≤ 2^b) (hd : dst+count ≤ 2^b) :
    ∃ t, Exec (.loop 3 body) s (1+count*(11+9*len)) t ∧ Outside s t dst count ∧
      ∀ z < count, ∀ i : Fin b, (t.mem (word b (dst+z))).val.testBit i.val = true ↔
        i.val < len ∧ s.mem (word b (src+i.val)) = word b (first+z) := by
  induction count generalizing s dst first with
  | zero => exact ⟨s, by simpa using (Exec.stop (c := body) hs.todo),
      fun _ _ => rfl, fun z hz => False.elim (by omega)⟩
  | succ count ih =>
    obtain ⟨u,he,hr,hf,hb⟩ := one hs hl hc (by omega)
    obtain ⟨t,hex,hout,ht⟩ := ih hr (by omega) (by omega) (by omega)
    have tick : 1 + (count+1)*(11+9*len) =
        1 + (9+9*len) + 1 + (1+count*(11+9*len)) := by rw [Nat.succ_mul]; omega
    rw [tick]
    refine ⟨t,.more (hs.todo ▸ nz hc) he hex, ?_, ?_⟩
    · intro a ha
      exact (hout a (by omega)).trans (hf a (by omega))
    · intro z hz i
      cases z with
      | zero =>
        have haddr : (word b dst).val = dst := word_exact (by omega)
        rw [Nat.add_zero, Nat.add_zero, hout _ (by omega)]
        exact hb i
      | succ z =>
        rw [show dst + (z+1) = dst+1+z by omega, show first+(z+1) = first+1+z by omega,
          ht z (by omega)]
        by_cases hi : i.val < len
        · have hh : (word b (src+i.val)).val = src+i.val := word_exact (by omega)
          rw [hf _ (by omega)]
        · simp [hi]

/-- Convert one raw contiguous chunk in a single static flat program.
The cost includes all loop tests, writes and the halt. -/
theorem pack {q : ℕ} (hl : len ≤ b) (hq : q < 2^b)
    (hs : src+len ≤ dst ∨ dst+q ≤ src) (hfit : src+len ≤ 2^b) (hd : dst+q ≤ 2^b)
    (hs₀ : s.reg 0 = word b src) (hs₁ : s.reg 1 = word b len)
    (hs₂ : s.reg 2 = word b dst) (hs₃ : s.reg 3 = word b q)
    (hspan : packer.span < 2^b) :
    ∃ t, RAM.run (compile packer) (4+q*(11+9*len)) (word b 0) s = some t ∧ Outside s t dst q ∧
      ∀ z < q, ∀ i : Fin b, (t.mem (word b (dst+z))).val.testBit i.val = true ↔
        i.val < len ∧ s.mem (word b (src+i.val)) = word b z := by
  have h : Ready (execute init s) src len dst 0 q := ⟨hs₀,hs₁,hs₂,hs₃,rfl,rfl⟩
  obtain ⟨t,hex,hout,hv⟩ := rows h hl hq hs hfit hd
  have he : Exec packer s (init.length+(1+q*(11+9*len))) t := .seq (block_exec _ _) hex
  rw [show 4+q*(11+9*len) = init.length+(1+q*(11+9*len))+1 by simp [init]; omega]
  refine ⟨t,he.run_compile hspan,hout,?_⟩
  intro z hz i
  have hw := hv z hz i
  rw [Nat.zero_add] at hw
  exact hw

/-- Active bits agree with the actual prepared image at this wire.
Inactive bits are cleared; no validity assumption is made on unused lanes.
Other wires and the serialized gate records are undisturbed. -/
theorem pack_image {F : Type} {q m : ℕ} (e : F ≃ Fin q) (gs : List (Gate m))
    (v : Fin b → Values F m) (z : Fin m) (x : Fin b → F)
    (hl : len ≤ b) (hq : q < 2^b) (fit : m*q + 4*gs.length ≤ 2^b)
    (hs : src+len ≤ z.val*q ∨ z.val*q + q ≤ src) (hfit : src+len ≤ 2^b)
    (hs₀ : s.reg 0 = word b src) (hs₁ : s.reg 1 = word b len)
    (hs₂ : s.reg 2 = base (codec e) b z) (hs₃ : s.reg 3 = word b q)
    (hv : ∀ i : Fin b, i.val < len → v i z = some (x i))
    (hraw : ∀ i : Fin b, i.val < len → (s.mem (word b (src+i.val))).val = (e (x i)).val)
    (hspan : packer.span < 2^b) :
    ∃ t, RAM.run (compile packer) (4+q*(11+9*len)) (word b 0) s = some t ∧
      Outside s t (z.val*q) q ∧
      (∀ i : Fin b, i.val < len → Enc (codec e) t (base (codec e) b z) i (x i)) ∧
      ∀ (y : F) (i : Fin b),
        let a := slot (codec e) (base (codec e) b z) y
        hit t a i ↔ i.val < len ∧ hit (start e gs v) a i := by
  have hm : z.val*q + q ≤ m*q := by
    have h := Nat.mul_le_mul_right q z.isLt
    rw [Nat.succ_mul] at h
    exact h
  have hd : z.val*q + q ≤ 2^b := by omega
  have hbase : s.reg 2 = word b (z.val*q) := by rw [hs₂, base, codec_len]
  obtain ⟨t,he,hf,ht⟩ := pack hl hq hs hfit hd hs₀ hs₁ hbase hs₃ hspan
  have hlayout : Layout (codec e) m b := layout e (by omega)
  have hbit (y : F) (i : Fin b) :
      hit t (slot (codec e) (base (codec e) b z) y) i ↔ i.val < len ∧ y = x i := by
    have hy := (e y).isLt
    have hslot : slot (codec e) (base (codec e) b z) y = word b (z.val*q + (e y).val) := by
      apply Fin.ext
      rw [hlayout.address, codec_len, word_exact (by omega)]
      rfl
    unfold hit
    rw [hslot, ht _ hy]
    by_cases hi : i.val < len
    · have hcmp : s.mem (word b (src+i.val)) = word b (e y).val ↔ y = x i := by
        rw [Fin.ext_iff, hraw i hi, word_exact (by omega)]
        exact ⟨fun h => (e.injective (Fin.ext h)).symm, by rintro rfl; rfl⟩
      rw [hcmp]
    · simp [hi]
  refine ⟨t,he,hf,?_,?_⟩
  · intro i hi y
    rw [hbit]
    simp [hi]
  · intro y i
    dsimp only
    rw [hbit]
    by_cases hi : i.val < len
    · rw [start_inputs e gs v fit i z (x i) (hv i hi) y]
    · simp [hi]

/-- Structured execution interface for composition inside a larger
matrix-processing program; the enclosing program supplies the halt. -/
theorem pack_exec {q : ℕ} (hl : len ≤ b) (hq : q < 2^b)
    (hs : src+len ≤ dst ∨ dst+q ≤ src) (hfit : src+len ≤ 2^b) (hd : dst+q ≤ 2^b)
    (hs₀ : s.reg 0 = word b src) (hs₁ : s.reg 1 = word b len)
    (hs₂ : s.reg 2 = word b dst) (hs₃ : s.reg 3 = word b q) :
    ∃ t, Exec packer s (3+q*(11+9*len)) t ∧ Outside s t dst q ∧
      ∀ z < q, ∀ i : Fin b, (t.mem (word b (dst+z))).val.testBit i.val = true ↔
        i.val < len ∧ s.mem (word b (src+i.val)) = word b z := by
  have h : Ready (execute init s) src len dst 0 q := ⟨hs₀,hs₁,hs₂,hs₃,rfl,rfl⟩
  obtain ⟨t,hex,hout,hv⟩ := rows h hl hq hs hfit hd
  have he : Exec packer s (init.length+(1+q*(11+9*len))) t := .seq (block_exec _ _) hex
  rw [show 3+q*(11+9*len) = init.length+(1+q*(11+9*len)) by simp [init]; omega]
  refine ⟨t,he,hout,?_⟩
  intro z hz i
  have hw := hv z hz i
  rw [Nat.zero_add] at hw
  exact hw

end WMI.Packed.Load

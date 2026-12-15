import WMI.PivotWord

/-!
# Append kernels for the two vectors of one accepted exchange

Each call first queries the current represented matrix and then writes the
new (not yet active) factor slot. U's normalization uses the inverse of the
same current pivot, which may itself be read by the separate inversion kernel.
The count must stay fixed throughout these two passes and increases only
after all coordinates have been appended. The sparse frame says that there
are no other writes. No subsequent exchange or pivot is supplied here.
-/
namespace WMI.PivotCache.Append

open WMI.RAM WMI.PivotCache.Word
variable {F : Type} [Field F] {q b r n : Nat}
variable {e : F ≃ Fin q} {s t : State b} {C : Cache F r n}
variable {cap pu pv pa ap mp sp ip : Nat} {i k : Fin r} {j f : Fin n}

private theorem add (x y : Nat) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : Nat) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

/-- The layout at one query site, including the live prefix of each factor. -/
structure Site (e : F ≃ Fin q) (s : State b) (C : Cache F r n)
    (cap pu pv pa ap mp : Nat) (i : Fin r) (j : Fin n) : Prop where
  registers : Registers (q := q) s C cap pu pv pa ap mp i j
  plus : Table e (·+·) s ap
  times : Table e (·*·) s mp
  u : Cells e s (pu+i.val*cap) (C.history.map fun o => o.u i)
  v : Cells e s (pv+j.val*cap) (C.history.map fun o => o.v j)
  base : s.mem (word b (pa+i.val*n+j.val)) = enc e b (C.base i j)

private theorem Site.query (h : Site e s C cap pu pv pa ap mp i j)
    (hf : C.history.length < 2^b) (h1 : 1 < 2^b) :
    ∃ t, Exec query s (15*C.history.length+10) t ∧ t.reg 63 = enc e b (C.eval i j) ∧
      t.mem = s.mem ∧ ∀ z : Reg, (z.val < 60 ∨ 70 < z.val) → t.reg z = s.reg z :=
  query_exec h.registers h.plus h.times h.u h.v h.base hf h1

def Inverses (e : F ≃ Fin q) (s : State b) (ip : Nat) : Prop :=
  ∀ x, s.mem (word b (ip+(e x).val)) = enc e b x⁻¹

def getInverse : List Op := [.alu .add 79 80 63, .load 79 79]

def inverse : Cmd := .seq query (block getInverse)

/-- Compute the pivot inverse from the current pivot coefficient, not from a
future pivot tape. The output can be reused by all U coordinates. -/
theorem inverse_exec (h : Site e s C cap pu pv pa ap mp i j)
    (hinv : Inverses e s ip) (hip : s.reg 80 = word b ip)
    (hf : C.history.length < 2^b) (h1 : 1 < 2^b) :
    ∃ t, Exec inverse s (15*C.history.length+12) t ∧
      t.reg 79 = enc e b (C.eval i j)⁻¹ ∧ t.mem = s.mem ∧
      ∀ z : Reg, (z.val < 60 ∨ 70 < z.val) → z ≠ 79 → t.reg z = s.reg z := by
  obtain ⟨u, run, val, mem, regs⟩ := h.query hf h1
  let t := execute getInverse u
  rw [show 15*C.history.length+12 = (15*C.history.length+10)+2 by omega]
  refine ⟨t, run.seq (block_exec getInverse _), ?_, mem, ?_⟩
  · change u.mem (Bin.eval .add (u.reg 80) (u.reg 63)) = _
    rw [mem, regs 80 (by decide), hip, val]
    simp only [enc, add]
    exact hinv _
  · intro z hz hne
    change ((u.put 79 _).put 79 _).reg z = _
    simp only [State.put_ne _ _ hne, regs z hz]

def putV : List Op :=
  [.alu .mul 84 73 71, .alu .add 84 76 84, .alu .add 84 84 85, .store 84 63]

def colAppend : Cmd := .seq query (block putV)

/-- Store one new V coordinate. Existing active V cells are preserved by
the frame lemma below when the reserved capacity is respected. -/
theorem col_exec (h : Site e s C cap pu pv pa ap mp i f)
    (save : s.reg 85 = word b C.history.length)
    (hf : C.history.length < 2^b) (h1 : 1 < 2^b) :
    ∃ t, Exec colAppend s (15*C.history.length+14) t ∧
      t.mem = (s.write (word b (pv+f.val*cap+C.history.length))
        (enc e b ((C.prepare i j).v f))).mem ∧
      ∀ z : Reg, (z.val < 60 ∨ 70 < z.val) → z ≠ 84 → t.reg z = s.reg z := by
  obtain ⟨u, run, val, mem, regs⟩ := h.query hf h1
  let t := execute putV u
  rw [show 15*C.history.length+14 = (15*C.history.length+10)+4 by omega]
  refine ⟨t, run.seq (block_exec putV _), ?_, ?_⟩
  · let ptr := Bin.eval .add (Bin.eval .add (u.reg 76)
        (Bin.eval .mul (u.reg 73) (u.reg 71))) (u.reg 85)
    have hp : ptr = word b (pv+f.val*cap+C.history.length) := by
      unfold ptr
      rw [regs 76 (by decide), regs 73 (by decide), regs 71 (by decide),
        h.registers.vbase, h.registers.col, h.registers.cap, mul, add]
      rw [regs 85 (by decide), save, add]
    change (u.write ptr (u.reg 63)).mem = _
    rw [hp, val]
    funext z
    simp [State.write, Cache.prepare, mem]
  · intro z hz hne
    change (((u.put 84 _).put 84 _).put 84 _).reg z = _
    simp only [State.put_ne _ _ hne, regs z hz]


/-- New U coordinate. r78 = pivot row, r79 = inverse, r81 = subtraction table,
r82/r83 = field zero/one. r85 is the count saved by the caller. -/
def putU : List Op :=
  [.alu .eq 84 72 78, .alu .mul 86 84 83,
   .alu .bxor 84 84 87, .alu .mul 84 84 82, .alu .bor 86 86 84,
   .alu .mul 84 88 86, .alu .add 84 81 84, .alu .add 84 84 63, .load 86 84,
   .alu .mul 84 88 86, .alu .add 84 89 84, .alu .add 84 84 79, .load 86 84,
   .alu .mul 84 72 71, .alu .add 84 75 84, .alu .add 84 84 85, .store 84 86]

def rowAppend : Cmd := .seq query (block putU)

structure Normalize (e : F ≃ Fin q) (s : State b) (C : Cache F r n) (sp : Nat)
    (i : Fin r) (j : Fin n) : Prop where
  pivotRow : s.reg 78 = word b i.val
  inv : s.reg 79 = enc e b (C.eval i j)⁻¹
  subPtr : s.reg 81 = word b sp
  zero : s.reg 82 = enc e b 0
  one : s.reg 83 = enc e b 1
  count : s.reg 85 = word b C.history.length
  sub : Table e (·-·) s sp

private theorem choose_unit (k i : Fin r) (h1 : 1 < 2^b)
    (hi : k.val < 2^b) (hj : i.val < 2^b) (hq : q ≤ 2^b) :
    let c := Bin.eval .eq (word b k.val) (word b i.val)
    Bin.eval .bor (Bin.eval .mul c (enc e b 1))
      (Bin.eval .mul (Bin.eval .bxor c (word b 1)) (enc e b 0)) =
        enc e b (if k = i then 1 else 0) := by
  intro c
  have hz : 0 < 2^b := by omega
  have h0 : (e 0).val < 2^b := (e 0).isLt.trans_le hq
  have h2 : (e 1).val < 2^b := (e 1).isLt.trans_le hq
  have hc : c = word b (if k = i then 1 else 0) := by
    unfold c
    simp only [Bin.eval, word_exact hi, word_exact hj, Fin.val_inj]
  rw [hc]
  by_cases he : k = i <;> simp [he, Bin.eval, enc, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h2]

theorem row_exec (h : Site e s C cap pu pv pa ap mp k j) (hn : Normalize e s C sp i j)
    (hone : s.reg 87 = word b 1) (hqreg : s.reg 88 = word b q) (hmreg : s.reg 89 = word b mp)
    (hf : C.history.length < 2^b) (h1 : 1 < 2^b) (hr : r ≤ 2^b) (hq : q ≤ 2^b) :
    ∃ t, Exec rowAppend s (15*C.history.length+27) t ∧
      t.mem = (s.write (word b (pu+k.val*cap+C.history.length))
        (enc e b ((C.prepare i j).u k))).mem ∧
      ∀ z : Reg, (z.val < 60 ∨ 70 < z.val) → z ≠ 84 → z ≠ 86 → t.reg z = s.reg z := by
  obtain ⟨u, run, val, mem, regs⟩ := h.query hf h1
  let t := execute putU u
  rw [show 15*C.history.length+27 = (15*C.history.length+10)+17 by omega]
  refine ⟨t, run.seq (block_exec putU _), ?_, ?_⟩
  · let c := Bin.eval .eq (u.reg 72) (u.reg 78)
    let v := Bin.eval .bor (Bin.eval .mul c (u.reg 83))
      (Bin.eval .mul (Bin.eval .bxor c (u.reg 87)) (u.reg 82))
    have hc : u.reg 87 = word b 1 := (regs 87 (by decide)).trans hone
    have hv : v = enc e b (if k = i then 1 else 0) := by
      unfold v c
      rw [regs 72 (by decide), h.registers.row, regs 78 (by decide), hn.pivotRow,
        regs 83 (by decide), hn.one, hc, regs 82 (by decide), hn.zero]
      exact choose_unit k i h1 (k.isLt.trans_le hr) (i.isLt.trans_le hr) hq
    let d := u.mem (Bin.eval .add (Bin.eval .add (u.reg 81)
        (Bin.eval .mul (u.reg 88) v)) (u.reg 63))
    have hrs : u.reg 88 = word b q ∧ u.reg 89 = word b mp :=
      ⟨(regs 88 (by decide)).trans hqreg, (regs 89 (by decide)).trans hmreg⟩
    have hd : d = enc e b ((if k = i then 1 else 0) - C.eval k j) := by
      unfold d
      rw [mem, regs 81 (by decide), hn.subPtr, hrs.1, hv, val]
      simp only [enc, mul, add]
      exact hn.sub _ _
    let a := u.mem (Bin.eval .add (Bin.eval .add (u.reg 89)
          (Bin.eval .mul (u.reg 88) d)) (u.reg 79))
    have ha : a = enc e b ((C.prepare i j).u k) := by
      unfold a
      rw [mem, hrs.1, hrs.2, hd, regs 79 (by decide), hn.inv]
      simp only [enc, mul, add]
      simp only [Cache.prepare, div_eq_mul_inv]
      exact h.times _ _
    let ptr := Bin.eval .add (Bin.eval .add (u.reg 75)
        (Bin.eval .mul (u.reg 72) (u.reg 71))) (u.reg 85)
    have hp : ptr = word b (pu+k.val*cap+C.history.length) := by
      unfold ptr
      rw [regs 75 (by decide), regs 72 (by decide), regs 71 (by decide), regs 85 (by decide),
        h.registers.ubase, h.registers.row, h.registers.cap, hn.count, mul, add, add]
    change (u.write ptr a).mem = _
    rw [hp, ha]
    funext z
    simp [State.write, mem]
  · intro z hz h84 h86
    simp only [t, putU, execute_cons, execute_nil, Op.exec, State.write_reg,
      State.put_ne _ _ h84, State.put_ne _ _ h86, regs z hz]

end WMI.PivotCache.Append

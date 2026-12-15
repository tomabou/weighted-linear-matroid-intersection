import WMI.Compiler

/-!
# Logarithmic packed lane extraction on the flat ISA

No bit-scan instruction or division is used. For mask x the test
((x >> p) << p) == x decides whether to skip the next p positions.
Power-of-two strides are halved until the least occupied lane is known.
-/
namespace WMI.Search.Lanes

open WMI.RAM
variable {b : Nat}

def First (x : Word b) (j : Nat) : Prop :=
  x.val.testBit j = true ∧ ∀ a < j, x.val.testBit a = false

theorem First.bound {x : Word b} {j : Nat} (h : First x j) : j < b := by
  by_cases hh : j < b
  · exact hh
  · have hle : x.val < 2^j := Nat.lt_of_lt_of_le x.isLt
      (Nat.pow_le_pow_right (by decide) (by omega))
    have := Nat.testBit_lt_two_pow hle
    simp [h.1] at this

theorem shiftR (x p : Word b) (hp : p.val < b) :
    (Bin.eval .shr x p).val = x.val >>> p.val := by
  simp only [Bin.eval, ite_eq_left hp]
  exact word_exact (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt)

theorem test (x p : Word b) {j : Nat} (hj : First x j) (hp : p.val < b) :
    Bin.eval .shl (Bin.eval .shr x p) p = x ↔ p.val ≤ j := by
  unfold Bin.eval
  simp only [ite_eq_left hp]
  have hx := word_exact (b:=b) (n:=x.val >>> p.val)
    (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt)
  constructor
  · intro he
    have hbit := congrArg (fun y : Word b => y.val.testBit j) he
    simp only [hx, word_val, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hj.1] at hbit
    simp at hbit
    omega
  · intro h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < p.val
    · have hz := hj.2 k (Nat.lt_of_lt_of_le hk h)
      simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.not_le_of_gt hk, hz]
    · by_cases hb : k < b
      · rw [hx, word_val, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
            Nat.testBit_shiftRight, Nat.add_sub_of_le (Nat.le_of_not_gt hk)]
        simp [hb, Nat.le_of_not_gt hk]
      · have hk' : x.val < 2^k := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        have hz := Nat.testBit_lt_two_pow hk'
        simp [Nat.testBit_mod_two_pow, hb, hz]

def skipBy (x p : Word b) : Word b :=
  Bin.eval .mul (Bin.eval .eq (Bin.eval .shl (Bin.eval .shr x p) p) x) p

theorem skipBy_val (x p : Word b) {j : Nat} (hj : First x j) (hp : p.val < b) :
    (skipBy x p).val = if p.val ≤ j then p.val else 0 := by
  have h := test x p hj hp
  have hw : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  unfold skipBy
  rw [Bin.eval]
  change (word b ((word b (if (Bin.eval .shl (Bin.eval .shr x p) p).val = x.val then 1 else 0)).val *
    p.val)).val = _
  simp only [← Fin.ext_iff, h]
  split
  · rw [word_exact hw, Nat.one_mul, word_round]
  · simp

theorem First.shift {x : Word b} {j : Nat} (h : First x j) (d : Word b)
    (hd : d.val ≤ j) : First (Bin.eval .shr x d) (j-d.val) := by
  have hb := h.bound
  unfold First
  rw [shiftR x d (by omega), Nat.testBit_shiftRight, Nat.add_sub_of_le hd]
  refine ⟨h.1, ?_⟩
  intro a ha
  rw [Nat.testBit_shiftRight]
  exact h.2 _ (by omega)

/-- Registers 0: mask, 1: initial stride, 2: output cursor. Scratch
12: shifted mask, 13: stride, 14: index, 15: one, 16-17: temporary. -/
def bisect : List Op :=
  [.alu .shr 16 12 13, .alu .shl 17 16 13, .alu .eq 17 17 12,
   .alu .mul 17 17 13, .alu .shr 12 12 17, .alu .add 14 14 17, .alu .shr 13 13 15]

structure Stable (s t : State b) : Prop where
  mem : t.mem = s.mem
  mask : t.reg 0 = s.reg 0
  stride : t.reg 1 = s.reg 1
  cursor : t.reg 2 = s.reg 2
  one : t.reg 15 = s.reg 15

theorem stable_refl (s : State b) : Stable s s := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Stable.trans {s t u : State b} (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨g.mem.trans h.mem, g.mask.trans h.mask, g.stride.trans h.stride,
   g.cursor.trans h.cursor, g.one.trans h.one⟩

theorem one_bisection (s : State b) (j : Nat) (hw : 1 < b) (one : (s.reg 15).val = 1)
    (hj : First (s.reg 12) j) (size : (s.reg 14).val+j < b)
    (stride : (s.reg 13).val < b) (window : j < (s.reg 13).val*2) :
    let t := execute bisect s
    Stable s t ∧ (t.reg 13).val = (s.reg 13).val / 2 ∧
    ∃ j', j' < (s.reg 13).val ∧ First (t.reg 12) j' ∧
      (t.reg 14).val+j' = (s.reg 14).val+j := by
  let d := skipBy (s.reg 12) (s.reg 13)
  have hd : d.val = if (s.reg 13).val ≤ j then (s.reg 13).val else 0 :=
    skipBy_val _ _ hj stride
  have le : d.val ≤ j := by split at hd <;> omega
  have hfit : (s.reg 14).val+d.val < 2^b := by have := Nat.lt_two_pow_self (n:=b); omega
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, j-d.val, ?_, hj.shift d le, ?_⟩
  · change (Bin.eval .shr (s.reg 13) (s.reg 15)).val = _
    rw [shiftR _ _ (by omega), one, Nat.shiftRight_eq_div_pow]
  · split at hd <;> omega
  · change (word b ((s.reg 14).val+d.val)).val + _ = _
    rw [word_exact hfit]
    omega

theorem locate (s : State b) (j d : Nat) (hw : 1 < b)
    (one : (s.reg 15).val = 1) (hj : First (s.reg 12) j)
    (size : (s.reg 14).val+j < b)
    (stride : (s.reg 13).val = 2^d) (fit : 2^d < b) (window : j < 2^d*2) :
    ∃ t, Exec (.loop 13 (block bisect)) s (9*(d+1)+1) t ∧ Stable s t ∧
      (t.reg 14).val = (s.reg 14).val+j := by
  induction d generalizing s j with
  | zero =>
    have nz : s.reg 13 ≠ word b 0 := by intro e; rw [e] at stride; simp at stride
    obtain ⟨hs, next, j', small, _, eq⟩ :=
      one_bisection s j hw one hj size (by omega) (by omega)
    have hz : (execute bisect s).reg 13 = word b 0 := by
      apply Fin.ext
      rw [next, stride]
      simp
    have hj' : j' = 0 := by rw [stride] at small; omega
    rw [hj', Nat.add_zero] at eq
    exact ⟨_, .more nz (block_exec _ _) (.stop hz), hs, eq⟩
  | succ d ih =>
    have pos : 0 < 2^(d+1) := Nat.pow_pos (by decide)
    have nz : s.reg 13 ≠ word b 0 := by
      intro e; rw [e] at stride; simp at stride; omega
    obtain ⟨hs, next, j', small, first, eq⟩ :=
      one_bisection s j hw one hj size (by omega) (by omega)
    rw [stride, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)] at next
    rw [Nat.pow_succ] at stride
    obtain ⟨t, run, ht, out⟩ := ih _ j' (by rw [hs.one, one]) first
      (by omega) next (by omega) (by omega)
    rw [show 9*(d+1+1)+1 = 1+bisect.length+1+(9*(d+1)+1) by simp [bisect]; omega]
    exact ⟨t, .more nz (block_exec _ _) run, hs.trans ht, out.trans eq⟩

def setup : List Op :=
  [.mov 12 0, .mov 13 1, .lit 14 0, .lit 15 1]

def emit : List Op :=
  [.alu .shl 16 15 14, .alu .bxor 0 0 16, .store 2 14, .alu .add 2 2 15]

def extract : Cmd := .seq (block setup) (.seq (.loop 13 (block bisect)) (block emit))

def eraseBit (x : Word b) (j : Nat) := word b (x.val ^^^ 2^j)

theorem erase_spec (x : Word b) {j : Nat} (h : First x j) (i : Nat) :
    (eraseBit x j).val.testBit i = (x.val.testBit i && decide (i ≠ j)) := by
  by_cases hi : i < b
  · simp only [eraseBit, word_val, Nat.testBit_mod_two_pow, Nat.testBit_xor,
      Nat.testBit_two_pow, decide_eq_true hi, Bool.true_and]
    by_cases e : i = j
    · subst i; simp [h.1]
    · simp [e, Ne.symm e]
  · have h₁ : (eraseBit x j).val < 2^i :=
      Nat.lt_of_lt_of_le (eraseBit x j).isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have h₂ : x.val < 2^i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow h₁, Nat.testBit_lt_two_pow h₂]

theorem extract_one (s : State b) (j d : Nat) (hw : 1 < b) (first : First (s.reg 0) j)
    (stride : (s.reg 1).val = 2^d) (fit : 2^d < b) (window : j < 2^d*2)
    (space : (s.reg 2).val + 1 < 2^b) :
    ∃ t, Exec extract s (9*(d+1)+9) t ∧
      t.reg 0 = eraseBit (s.reg 0) j ∧ t.reg 1 = s.reg 1 ∧
      (t.reg 2).val = (s.reg 2).val + 1 ∧
      t.mem (s.reg 2) = word b j ∧
      ∀ p, p ≠ s.reg 2 → t.mem p = s.mem p := by
  let u := execute setup s
  have hw1 : 1 < 2^b := Nat.one_lt_two_pow (by omega)
  have init : (u.reg 15).val = 1 ∧ (u.reg 14).val = 0 := by
    simp [u, setup, Op.exec, State.put, Nat.mod_eq_of_lt hw1]
  have hu : (u.reg 13).val = 2^d := stride
  have hj := first.bound
  obtain ⟨v, run, hv, idx⟩ := locate u j d hw init.1 first (by rw [init.2]; omega) hu fit window
  rw [init.2, Nat.zero_add] at idx
  have h0 : v.reg 0 = s.reg 0 := hv.mask
  have h1 : v.reg 1 = s.reg 1 := hv.stride
  have h2 : v.reg 2 = s.reg 2 := hv.cursor
  have h15 : (v.reg 15).val = 1 := congrArg Fin.val hv.one |>.trans init.1
  have hm : v.mem = s.mem := hv.mem
  have hval : v.reg 14 = word b j := by rw [← idx, word_round]
  rw [show 9*(d+1)+9 = setup.length + (9*(d+1)+1 + emit.length) by
    simp [setup, emit]; omega]
  refine ⟨execute emit v, .seq (block_exec _ _) (.seq run (block_exec _ _)), ?_⟩
  have he : (Bin.eval .shl (v.reg 15) (v.reg 14)).val = 2^j := by
    rw [Bin.eval, idx, h15, ite_eq_left hj, Nat.shiftLeft_eq, Nat.one_mul,
      word_exact (Nat.pow_lt_pow_right (by decide) hj)]
  simp [emit, Op.exec, State.put, State.write, h0, h1, h2, hm]
  refine ⟨?_, ?_, hval, ?_⟩
  · rw [Bin.eval, he]; rfl
  · rw [Bin.eval, h15, word_exact space]
  · intro p h hp; exact False.elim (h hp)

def indices (x : Word b) : List Nat :=
  (List.range b).filter x.val.testBit

structure Occupied (x : Word b) (js : List Nat) : Prop where
  bit : ∀ j, x.val.testBit j = true ↔ j ∈ js
  increasing : js.Pairwise (· < ·)

theorem full (x : Word b) : Occupied x (indices x) := by
  constructor
  · intro j
    simp only [indices, List.mem_filter, List.mem_range]
    constructor
    · intro h
      by_cases hj : j < b
      · exact ⟨hj,h⟩
      · have hle : x.val < 2^j := Nat.lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hle] at h
        contradiction
    · exact And.right
  · exact List.Pairwise.filter _ List.pairwise_lt_range

theorem Occupied.cons {x : Word b} {j : Nat} {js : List Nat} (h : Occupied x (j :: js)) :
    First x j ∧ Occupied (eraseBit x j) js := by
  have inc := List.pairwise_cons.mp h.increasing
  have head : First x j := by
    refine ⟨(h.bit j).mpr (List.mem_cons_self ..), ?_⟩
    intro i hi
    by_cases bit : x.val.testBit i = true
    · rcases List.mem_cons.mp ((h.bit i).mp bit) with e | e
      · omega
      · have := inc.1 _ e; omega
    · simp [bit]
  refine ⟨head, ?_, inc.2⟩
  intro i
  rw [erase_spec x head i]
  simp only [Bool.and_eq_true, h.bit, List.mem_cons, decide_eq_true_eq]
  constructor
  · rintro ⟨e|e, f⟩
    · contradiction
    · exact e
  · intro e
    exact ⟨Or.inr e, Nat.ne_of_gt (inc.1 _ e)⟩

def Written (s : State b) (p : Nat) : List Nat → Prop
  | [] => True
  | j :: js => s.mem (word b p) = word b j ∧ Written s (p+1) js

def enumerate : Cmd := .loop 0 extract

theorem enumerate_exact (s : State b) (js : List Nat) (d : Nat)
    (hw : 1 < b) (mask : Occupied (s.reg 0) js)
    (stride : (s.reg 1).val = 2^d) (fit : 2^d < b) (window : b ≤ 2^d*2)
    (space : (s.reg 2).val + js.length < 2^b) :
    ∃ t, Exec enumerate s (js.length * (9*(d+1)+11)+1) t ∧
      t.reg 0 = word b 0 ∧ t.reg 1 = s.reg 1 ∧
      (t.reg 2).val = (s.reg 2).val + js.length ∧
      Written t (s.reg 2).val js ∧
      ∀ p : Word b, p.val < (s.reg 2).val ∨ (t.reg 2).val ≤ p.val → t.mem p = s.mem p := by
  induction js generalizing s with
  | nil =>
    have zero : s.reg 0 = word b 0 := by
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      have hz : (s.reg 0).val.testBit i ≠ true := fun h => by
        have := (mask.bit i).mp h
        contradiction
      simp [hz]
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    exact ⟨s, .stop zero, zero, rfl, rfl, trivial, fun _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨first, rest⟩ := mask.cons
    have h := first.bound
    rw [List.length_cons] at space ⊢
    obtain ⟨u, run, erased, saved, cursor, wrote, frame⟩ :=
      extract_one s j d hw first stride fit (by omega) (by omega)
    rw [← erased] at rest
    obtain ⟨t, run', zero, saved', cursor', wrote', frame'⟩ :=
      ih u rest (by rw [saved, stride]) (by omega)
    have nz : s.reg 0 ≠ word b 0 := by
      intro e
      have bit := first.1
      simp [e] at bit
    refine ⟨t, ?_, zero, saved'.trans saved, by omega, ?_, ?_⟩
    · rw [show (js.length+1)*(9*(d+1)+11)+1 =
        1+(9*(d+1)+9)+1+(js.length*(9*(d+1)+11)+1) by
        rw [Nat.succ_mul]; omega]
      exact .more nz run run'
    · rw [Written, word_round, frame' _ (Or.inl (by omega)), ← cursor]
      exact ⟨wrote, wrote'⟩
    · intro p hp
      have ne : p ≠ s.reg 2 := by intro e; subst p; omega
      exact (frame' p (by omega)).trans (frame _ ne)

/-- With b>1 the stride is the largest power of two strictly below b.
There is one exit check and one halt even for an empty word. -/
theorem enumerate_program (s : State b) (hw : 1 < b)
    (stride : (s.reg 1).val = 2^((b-1).log2))
    (textFit : enumerate.span < 2^b)
    (space : (s.reg 2).val + (indices (s.reg 0)).length < 2^b) :
    ∃ t, run (compile enumerate)
      ((indices (s.reg 0)).length * (9*((b-1).log2+1)+11)+2) (word b 0) s = some t ∧
      t.reg 0 = word b 0 ∧ t.reg 1 = s.reg 1 ∧
      (t.reg 2).val = (s.reg 2).val + (indices (s.reg 0)).length ∧
      Written t (s.reg 2).val (indices (s.reg 0)) ∧
      ∀ p : Word b, p.val < (s.reg 2).val ∨ (t.reg 2).val ≤ p.val → t.mem p = s.mem p := by
  have fit : 2^((b-1).log2) < b := by
    have := Nat.log2_self_le (n:=b-1) (by omega); omega
  have window : b ≤ 2^((b-1).log2)*2 := by
    have h := Nat.lt_log2_self (n:=b-1)
    rw [Nat.pow_succ] at h
    omega
  obtain ⟨t, run, result⟩ :=
    enumerate_exact s _ _ hw (full (s.reg 0)) stride fit window space
  exact ⟨t, run.run_compile textFit, result⟩

end WMI.Search.Lanes


import WMI.PackedWalk
import Init.Data.BitVec.Bitblast

/-! The elementary two-word dyadic transpose gate for Step layouts.
For the row pair distinguished by index bit h, the exchanged bits are
selected and moved by literal scalar Word-RAM ALU operations. -/
namespace WMI.StepTranspose
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b L h : ℕ}

def bit (a : Word b) (j : ℕ) : Bool := a.val.testBit j
def toggle (h j : ℕ) := j ^^^ 2^h

theorem toggle_bit (h a j : ℕ) :
    (toggle h a).testBit j = (a.testBit j ^^ decide (h=j)) := by
  simp [toggle,Nat.testBit_xor,Nat.testBit_two_pow]

theorem toggle_diff (a h : ℕ) : (toggle h a).testBit h = !a.testBit h := by
  simp [toggle_bit]

theorem toggle_involutive (a h : ℕ) : toggle h (toggle h a) = a := by
  simp [toggle,Nat.xor_assoc]

theorem toggle_lt {a H h : ℕ} (ha : a < 2^H) (hh : h < H) : toggle h a < 2^H :=
  Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by decide) hh)

theorem band_bit (a c : Word b) {j : ℕ} (hj : j < b) :
    bit (Bin.eval .band a c) j = (bit a j && bit c j) := by
  simp [bit,Bin.eval,Nat.testBit_mod_two_pow,hj,Nat.testBit_and]

theorem bor_bit (a c : Word b) {j : ℕ} (hj : j < b) :
    bit (Bin.eval .bor a c) j = (bit a j || bit c j) := by
  simp [bit,Bin.eval,Nat.testBit_mod_two_pow,hj,Nat.testBit_or]

theorem bxor_bit (a c : Word b) {j : ℕ} (hj : j < b) :
    bit (Bin.eval .bxor a c) j = (bit a j ^^ bit c j) := by
  simp [bit,Bin.eval,Nat.testBit_mod_two_pow,hj,Nat.testBit_xor]

theorem shl_bit (a : Word b) {d j : ℕ} (hd : d < b) (hj : j < b) :
    bit (Bin.eval .shl a (word b d)) j = (decide (d ≤ j) && bit a (j-d)) := by
  have hf := hd.trans (Nat.lt_two_pow_self (n:=b))
  unfold bit Bin.eval
  rw [word_exact hf,ite_eq_left hd,word_val,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  simp [hj]

theorem shr_bit (a : Word b) {d j : ℕ} (hd : d < b) (hj : j < b) :
    bit (Bin.eval .shr a (word b d)) j = bit a (j+d) := by
  have hf := hd.trans (Nat.lt_two_pow_self (n:=b))
  change ((if (word b d).val < b then word b (a.val >>> (word b d).val) else word b 0) : Word b).val.testBit j = _
  rw [word_exact hf,ite_eq_left hd,word_val,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [bit,hj,Nat.add_comm d j]

theorem bit_word {a j : ℕ} (hj : j < b) : bit (word b a) j = a.testBit j := by
  simp [bit,Nat.testBit_mod_two_pow,hj]

theorem and_singleton (a h : ℕ) : a &&& 2^h = if a.testBit h then 2^h else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases h' : j=h
  · subst j
    cases a.testBit h <;> simp
  · have hn : h ≠ j := Ne.symm h'
    cases a.testBit h <;> simp [hn]

theorem toggle_low (a h : ℕ) (hz : a.testBit h = false) : toggle h a = a+2^h := by
  let w := a+2^h+1
  have ha : a < 2^w := (Nat.le_add_right a (2^h) |>.trans (Nat.le_succ _)).trans_lt Nat.lt_two_pow_self
  have hp : 2^h < 2^w := (Nat.le_add_left (2^h) a |>.trans (Nat.le_succ _)).trans_lt Nat.lt_two_pow_self
  let A := BitVec.ofNat w a
  let B := BitVec.ofNat w (2^h)
  have hx : A.toNat = a := Nat.mod_eq_of_lt ha
  have hy : B.toNat = 2^h := Nat.mod_eq_of_lt hp
  have disj : A &&& B = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and,hx,hy,and_singleton,hz]
  have hx1 := BitVec.toNat_add_of_and_eq_zero disj
  have hx2 := BitVec.add_eq_or_of_and_eq_zero A B disj
  rw [hx2,BitVec.toNat_or,hx,hy] at hx1
  rw [← hx1]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [toggle_bit, Nat.testBit_or,Nat.testBit_two_pow]
  by_cases e : h=j
  · subst j; simp [hz]
  · simp [e]

theorem toggle_high (a h : ℕ) (hz : a.testBit h = true) : toggle h a = a-2^h := by
  have v : (toggle h a).testBit h = false := by simp [toggle_diff,hz]
  have t := toggle_low (toggle h a) h v
  rw [toggle_involutive] at t
  omega

def MaskAt (m : Word b) (L h : ℕ) : Prop := ∀ j<L, bit m j = !j.testBit h

def exchange (a c m : Word b) (h : ℕ) :=
  Bin.eval .band (Bin.eval .bxor (Bin.eval .shr a (word b (2^h))) c) m

def lowOut (a c m : Word b) (h : ℕ) :=
  Bin.eval .bxor a (Bin.eval .shl (exchange a c m h) (word b (2^h)))

def highOut (a c m : Word b) (h : ℕ) := Bin.eval .bxor c (exchange a c m h)

theorem lowOut_correct (a c : Word b) {m : Word b} (M : MaskAt m L h) (hL : L ≤ b)
    (hs : 2^h < b) {j : ℕ} (hj : j < L) :
    bit (lowOut a c m h) j = if j.testBit h then bit c (toggle h j) else bit a j := by
  unfold lowOut
  rw [bxor_bit _ _ (hj.trans_le hL),shl_bit _ hs (hj.trans_le hL)]
  by_cases jh : j < 2^h
  · simp [show ¬2^h≤j by omega,Nat.testBit_lt_two_pow jh]
  have ge : 2^h ≤ j := by omega
  have hj' : j-2^h < L := (Nat.sub_le _ _).trans_lt hj
  have hjb : j-2^h < b := hj'.trans_le hL
  have hb' := Nat.testBit_two_pow_add_eq (j-2^h) h
  rw [Nat.add_sub_of_le ge] at hb'
  unfold exchange
  rw [band_bit _ _ hjb,M _ hj',bxor_bit _ _ hjb,shr_bit _ hs hjb,
    Nat.sub_add_cancel ge]
  cases e : j.testBit h
  · cases y : (j-2^h).testBit h <;> simp_all
  · have g : (j-2^h).testBit h = false := by cases s : (j-2^h).testBit h <;> simp_all
    rw [toggle_high _ _ e]
    simp only [g,Bool.not_false,decide_eq_true ge,Bool.true_and,Bool.and_true,ite_true]
    cases bit a j <;> cases bit c (j-2^h) <;> decide

theorem highOut_correct (a c : Word b) {m : Word b} (M : MaskAt m L h) (hL : L ≤ b)
    (hs : 2^h < b) {j : ℕ} (hj : j < L) :
    bit (highOut a c m h) j = if j.testBit h then bit c j else bit a (toggle h j) := by
  unfold highOut exchange
  rw [bxor_bit _ _ (hj.trans_le hL),band_bit _ _ (hj.trans_le hL),M _ hj,
    bxor_bit _ _ (hj.trans_le hL),shr_bit _ hs (hj.trans_le hL)]
  cases e : j.testBit h
  · rw [toggle_low _ _ e]
    simp only [Bool.not_false,Bool.and_true]
    cases bit c j <;> cases bit a (j+2^h) <;> decide
  · simp

/-- r44 holds (2^h), r45 the corresponding low-column mask,
r50/r51 the two distinct physical addresses. Other planes are untouched. -/
def pair : List Op :=
  [.load 52 50,.load 53 51,.alu .shr 54 52 44,.alu .bxor 54 54 53,
    .alu .band 54 54 45,.alu .shl 55 54 44,.alu .bxor 52 52 55,
    .alu .bxor 53 53 54,.store 50 52,.store 51 53]

theorem pair_exec {s : State b} {a c m : Word b}
    (A : s.reg 50 = a) (B : s.reg 51 = c) (M : s.reg 45 = m)
    (D : s.reg 44 = word b (2^h)) :
    let t := execute pair s
    Exec (block pair) s 10 t ∧
      t.mem = ((s.write a (lowOut (s.mem a) (s.mem c) m h)).write
        c (highOut (s.mem a) (s.mem c) m h)).mem := by
  intro t
  refine ⟨block_exec _ _,?_⟩
  let x := s.mem (s.reg 50)
  let y := s.mem (s.reg 51)
  let v := Bin.eval .band (Bin.eval .bxor (Bin.eval .shr x (s.reg 44)) y) (s.reg 45)
  change ((s.write (s.reg 50) (Bin.eval .bxor x (Bin.eval .shl v (s.reg 44)))).write
    (s.reg 51) (Bin.eval .bxor y v)).mem = _
  dsimp [v,x,y]
  rw [A,B,M,D]
  rfl

end WMI.StepTranspose

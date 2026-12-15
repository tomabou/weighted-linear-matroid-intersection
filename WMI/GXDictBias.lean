import WMI.GXDictLookup
import WMI.GXSerial

/-!
# Exact signed splitting, without integer division

For P = 2^s, add H = 2^(b-1) before taking high and low parts of
the two's-complement price. H/P is a common translation of all
quotients. Reserving one predecessor even for a negative basic price
requires P units of headroom at the low end.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build
open WMI.RAM Lane Rank
variable {b r : ℕ} {x : ℤ} {s : State b}

def bits (r : ℕ) := (5*r+1).log2 + 1
def half (b : ℕ) := 2^(b-1)
def offset (b r : ℕ) := 2^(b-1-bits r)
def bias (b r : ℕ) (v : ℤ) := (v + (offset b r : ℤ)).toNat
def quotient (r : ℕ) (x : ℤ) := x / (radix r : ℤ)
def code (b r : ℕ) (x : ℤ) := bias b r (quotient r x)
def shifted (b : ℕ) (x : ℤ) := (x+(half b : ℤ)).toNat
def Clean (b r : ℕ) (x : ℤ) := 2*(x.natAbs + radix r) < 2^b

theorem half_size (h : 0 < b) : 2^b = 2 * half b := by
  unfold half
  conv => lhs; rw [←Nat.sub_add_cancel h,pow_succ']

theorem Clean.span (h : Clean b r x) : bits r < b := by
  have hlt : 2^bits r < (2:ℕ)^b := by
    change radix r < _
    unfold Clean at h;omega
  by_contra! he
  exact hlt.not_ge (Nat.pow_le_pow_right (by decide) he)

theorem Clean.large (h : Clean b r x) : 1 < b := by
  have := h.span
  unfold bits at this;omega

theorem Clean.split (h : Clean b r x) : half b = offset b r * radix r := by
  have := h.span
  change 2^(b-1) = 2^(b-1-bits r) * (2:ℕ)^bits r
  rw [←pow_add,Nat.sub_add_cancel (by omega)]

theorem Clean.shift (h : Clean b r x) :
    (shifted b x : ℤ) = x+(half b : ℤ) ∧ radix r ≤ shifted b x ∧ shifted b x < 2^b := by
  have := half_size (show 0 < b by have := h.large;omega)
  unfold Clean at h
  unfold shifted;omega

theorem Clean.parts (h : Clean b r x) :
    ((shifted b x / radix r : ℕ) : ℤ) = quotient r x + offset b r ∧
    shifted b x % radix r = low (radix r) x := by
  have hpos : (0:ℤ) < radix r := by have := (radix_size r).1;omega
  constructor
  · rw [Int.natCast_ediv,h.shift.1,h.split,Int.natCast_mul,Int.add_mul_ediv_right _ _ hpos.ne']
    rfl
  · rw [low,←Int.toNat_natCast (shifted b x % radix r),Int.natCast_mod,h.shift.1,
      h.split,Int.natCast_mul,Int.add_mul_emod_self_right]

theorem Clean.quot (h : Clean b r x) :
    1 ≤ quotient r x + (offset b r : ℤ) ∧ code b r x = shifted b x / radix r ∧
      code b r x < 2^b := by
  have hp : 0 < radix r := by have := (radix_size r).1;omega
  have ge : 1 ≤ shifted b x / radix r := (Nat.le_div_iff_mul_le hp).mpr
    (by rw [one_mul];exact h.shift.2.1)
  have lt := (Nat.div_le_self (shifted b x) (radix r)).trans_lt h.shift.2.2
  have := h.parts.1
  unfold code bias;omega

theorem Clean.pred (h : Clean b r x) :
    bias b r (quotient r x - 1) + 1 = code b r x := by
  have := h.quot.1;unfold code bias;omega

def cutKey : List Op := [.alu .add 28 28 22,.alu .shr 26 28 23,.alu .band 27 28 24]

structure Constants (s : State b) (r : ℕ) : Prop where
  one : s.reg 13 = word b 1
  zero : s.reg 14 = word b 0
  high : s.reg 22 = word b (half b)
  shift : s.reg 23 = word b (bits r)
  mask : s.reg 24 = word b (radix r-1)
  radixWord : s.reg 25 = word b (radix r)

theorem cut (h : Constants s r) (key : s.reg 28 = Signed.enc b x) (fit : Clean b r x) :
    (execute cutKey s).reg 26 = word b (code b r x) ∧
    (execute cutKey s).reg 27 = word b (low (radix r) x) := by
  let t := execute cutKey s
  have sh : t.reg 28 = word b (shifted b x) := by
    change Bin.eval .add (s.reg 28) (s.reg 22) = _
    rw [key,h.high,←Signed.enc_nat,Signed.add,←fit.shift.1,Signed.enc_nat]
  constructor
  · change Bin.eval .shr (t.reg 28) (s.reg 23) = _
    rw [sh,h.shift,Bin.eval,word_exact fit.shift.2.2,word_exact
      (fit.span.trans Nat.lt_two_pow_self),ite_eq_left fit.span,Nat.shiftRight_eq_div_pow,
      fit.quot.2.1]
    rfl
  · change Bin.eval .band (t.reg 28) (s.reg 24) = _
    rw [sh,h.mask,Bin.eval,word_exact fit.shift.2.2,
      word_exact (show radix r-1 < 2^b by have := fit.shift;omega),radix,
      Nat.and_two_pow_sub_one_eq_mod]
    exact congrArg (word b) fit.parts.2

end WMI.GX.Net.Physical.Book.Link.Build

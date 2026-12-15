import WMI.Cold
import WMI.GXHungarian

/-!
# Scalar Word-RAM code for signed GX prices

Weights on the cold tape use signed magnitude. External registers holding
prices use two's complement, without a signed ISA primitive. Arithmetic
below is exact as a modular identity for all integers. All claims about
decoding or ordering require and state the corresponding no-wrap bounds.
-/
namespace WMI.Signed

open WMI.RAM WMI.Contract WMI.GX

variable {b : Nat} {x y : Int}

/-- A two's-complement word. -/
def enc (b : Nat) (x : Int) : Word b := word b (x % ((2^b : Nat) : Int)).toNat

def Fits (b : Nat) (x : Int) : Prop := 2 * x.natAbs < 2^b

def dec (w : Word b) : Int :=
  if 2*w.val < 2^b then w.val else (w.val : Int) - (2^b : Nat)

theorem enc_nat (b z : Nat) : enc b z = word b z := by
  unfold enc
  rw [← Int.natCast_mod, Int.toNat_natCast]
  apply Fin.ext
  exact Nat.mod_mod _ _

theorem enc_val (b : Nat) (z : Int) :
    ((enc b z).val : Int) = z % ((2^b : Nat) : Int) := by
  have hp : 0 < ((2^b : Nat) : Int) := by positivity
  have h := Int.emod_nonneg z hp.ne'
  have g := Int.emod_lt_of_pos z hp
  unfold enc
  rw [word_exact (by omega), Int.toNat_of_nonneg h]

theorem enc_zero (b : Nat) : enc b 0 = word b 0 := enc_nat _ 0
theorem enc_one (b : Nat) : enc b 1 = word b 1 := enc_nat _ 1

theorem exact_decode (hx : Fits b x) : dec (enc b x) = x := by
  unfold Fits at hx
  have hv := enc_val b x
  by_cases hp : 0 ≤ x
  · rw [Int.emod_eq_of_lt hp (by omega)] at hv
    unfold dec
    split <;> omega
  · rw [← Int.add_emod_right x ((2^b : Nat) : Int),
        Int.emod_eq_of_lt (by omega) (by omega)] at hv
    unfold dec
    split <;> omega

theorem enc_inj (hx : Fits b x) (hy : Fits b y) : enc b x = enc b y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [← exact_decode hx, ← exact_decode hy, h]

theorem add (b : Nat) (x y : Int) :
    Bin.eval .add (enc b x) (enc b y) = enc b (x+y) := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Bin.eval, word_val, Int.natCast_mod, Int.natCast_add, enc_val, enc_val, enc_val]
  exact (Int.add_emod _ _ _).symm

theorem sub (b : Nat) (x y : Int) :
    Bin.eval .sub (enc b x) (enc b y) = enc b (x-y) := by
  have hle : (enc b y).val ≤ (enc b x).val + 2^b := by
    have := (enc b y).isLt
    omega
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Bin.eval, word_val, Int.natCast_mod, Int.natCast_sub hle, Int.natCast_add,
    enc_val, enc_val, enc_val, add_sub_right_comm, Int.add_emod_right]
  exact (Int.sub_emod _ _ _).symm

theorem mul (b : Nat) (x y : Int) :
    Bin.eval .mul (enc b x) (enc b y) = enc b (x*y) := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Bin.eval, word_val, Int.natCast_mod, Int.natCast_mul, enc_val, enc_val, enc_val]
  exact (Int.mul_emod _ _ _).symm

/-- No saturation is implicit in subtraction. A mask turns modular
underflow into the nonnegative part, as used in Hungarian adjustment. -/
private def delta (one u v : Word b) :=
  Bin.eval .mul (Bin.eval .sub u v) (Bin.eval .bxor (Bin.eval .lt u v) one)

theorem delta_correct {D d : Nat} (h : 1 < 2^b) (hD : D < 2^b) (hd : d < 2^b) :
    delta (word b 1) (word b D) (word b d) = word b (D-d) := by
  unfold delta
  rw [show Bin.eval .lt (word b D) (word b d) = word b (if D < d then 1 else 0) by rw [Bin.eval, word_exact hD, word_exact hd]]
  by_cases hlt : D < d
  · rw [ite_eq_left hlt, Nat.sub_eq_zero_of_le hlt.le]
    simp only [Bin.eval, word_exact h, Nat.xor_self, word_val, Nat.zero_mod, Nat.mul_zero]
  · rw [ite_eq_right hlt]
    have g : Bin.eval .bxor (word b 0) (word b 1) = word b 1 := by
      rw [Bin.eval, word_exact (by omega : 0 < 2^b), word_exact h]
      rfl
    rw [g, ← enc_nat b D, ← enc_nat b d, ← enc_one, sub, mul, mul_one, ← Int.natCast_sub (by omega : d ≤ D), enc_nat]

/-! ## Signed input conversion. r211 is the weight returned by Cold.read;
r220 receives its internal encoding. -/

def convert : List Op :=
  [.lit 217 1, .alu .shr 218 211 217, .alu .band 219 211 217,
   .alu .mul 219 218 219, .alu .add 219 219 219, .alu .sub 220 218 219]

variable {s : State b}

theorem convert_exact (hb : 1 < b) (hw : (s.reg 211).val = encodeInt x) :
    let t := execute convert s
    Exec (block convert) s 6 t ∧ t.mem = s.mem ∧ t.reg 220 = enc b x ∧
      dec (t.reg 220) = x := by
  intro t
  have h : 1 < 2^b := by exact hb.trans Nat.lt_two_pow_self
  have hx : Fits b x := by
    have hval := (s.reg 211).isLt
    unfold Fits
    unfold encodeInt at hw
    split at hw <;> omega
  let m := Bin.eval .shr (s.reg 211) (word b 1)
  let a := Bin.eval .band (s.reg 211) (word b 1)
  have hm : m = enc b (x.natAbs : Int) := by
    unfold m
    rw [Bin.eval, hw, word_exact h, ite_eq_left hb, Nat.shiftRight_eq_div_pow, enc_nat]
    congr 1
    unfold encodeInt
    split <;> omega
  have ha : a = enc b (if x < 0 then 1 else 0) := by
    unfold a
    rw [Bin.eval, hw, word_exact h, Nat.and_one_is_mod]
    split <;> rename_i hsign <;> simp [encodeInt, hsign, enc_one, enc_zero]
  have he : t.reg 220 = enc b x := by
    change Bin.eval .sub m (Bin.eval .add (Bin.eval .mul m a) (Bin.eval .mul m a)) = _
    rw [hm, ha, mul, add, sub]
    congr 1
    split <;> simp only [mul_one, mul_zero] <;> omega
  exact ⟨block_exec convert _, rfl, he, by rw [he, exact_decode hx]⟩

/-! ## Eligibility and Double. r220=weight, r221=left price,
r222=negated right price, r223=matched bit, r224=signed next digit.
r225..227 scratch. -/

def eligible : List Op :=
  [.lit 225 1, .alu .sub 225 220 225, .alu .sub 226 221 222,
   .alu .eq 227 226 225, .alu .bor 227 227 223]

variable {l r : Key} {w β : Int} {m : Bool}

structure Pair (s : State b) (l r : Key) (w : Int) (m : Bool) : Prop where
  wt : s.reg 220 = enc b w
  lp : s.reg 221 = enc b l.p
  rp : s.reg 222 = enc b r.p
  matched : s.reg 223 = word b m.toNat

theorem eligible_exact (h : Pair s l r w m) (hb : 1 < 2^b)
    (hd : Fits b (l.p - r.p)) (hw : Fits b (w-1)) :
    let t := execute eligible s
    Exec (block eligible) s 5 t ∧ t.mem = s.mem ∧ Pair t l r w m ∧
    ((t.reg 227).val = 1 ↔ Eligible m w l r) := by
  intro t
  refine ⟨block_exec _ _, rfl, ⟨h.wt, h.lp, h.rp, h.matched⟩, ?_⟩
  change (Bin.eval .bor (Bin.eval .eq (Bin.eval .sub (s.reg 221) (s.reg 222))
    (Bin.eval .sub (s.reg 220) (word b 1))) (s.reg 223)).val = 1 ↔ _
  rw [h.lp, h.rp, h.wt, h.matched, ← enc_one, sub, sub]
  have h0 : 0 < 2^b := by omega
  have hi := enc_inj hd hw
  have hv : (enc b (l.p-r.p)).val = (enc b (w-1)).val ↔ l.p-r.p = w-1 :=
    Fin.val_inj.trans hi
  cases m <;> by_cases hz : l.p-r.p = w-1 <;>
    simp only [Bin.eval, hv, hz, Eligible, show Bool.toNat false = 0 from rfl, show Bool.toNat true = 1 from rfl, word_exact hb,
      word_exact h0, ↓reduceIte, Nat.zero_or, Nat.or_zero, Nat.or_self,
      Bool.false_eq_true, false_or, true_or, Nat.zero_ne_one]

def double : List Op :=
  [.lit 225 1, .alu .add 220 220 220, .alu .add 220 220 224,
   .alu .add 221 221 221, .alu .add 221 221 225,
   .alu .add 222 222 222, .alu .sub 222 222 225, .lit 223 0]

theorem double_exact (h : Pair s l r w m) (hd : s.reg 224 = enc b β)
    (hw : PairOK m w l r) (hβ : -1 ≤ β ∧ β ≤ 1)
    (fw : Fits b (2*w+β)) (fl : Fits b (2*l.p+1)) (fr : Fits b (2*r.p-1)) :
    let t := execute double s
    let l' : Key := ⟨2*l.p+1, 1, false⟩
    let r' : Key := ⟨2*r.p-1, 0, false⟩
    Exec (block double) s 8 t ∧ t.mem = s.mem ∧ Pair t l' r' (2*w+β) false ∧
    PairOK false (2*w+β) l' r' ∧
    dec (t.reg 220) = 2*w+β ∧ dec (t.reg 221) = l'.p ∧ dec (t.reg 222) = r'.p := by
  intro t l' r'
  have h' : Pair t l' r' (2*w+β) false := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · change Bin.eval .add (Bin.eval .add (s.reg 220) (s.reg 220)) (s.reg 224) = _
      rw [h.wt, hd, add, add, two_mul]
    · change Bin.eval .add (Bin.eval .add (s.reg 221) (s.reg 221)) (word b 1) = enc b (2*l.p+1)
      rw [h.lp, ← enc_one, add, add, two_mul]
    · change Bin.eval .sub (Bin.eval .add (s.reg 222) (s.reg 222)) (word b 1) = enc b (2*r.p-1)
      rw [h.rp, ← enc_one, add, sub, two_mul]
  exact ⟨block_exec double _, rfl, h', hw.double hβ, by rw [h'.wt, exact_decode fw],
    by rw [h'.lp]; exact exact_decode fl, by rw [h'.rp]; exact exact_decode fr⟩

/-! ## Hungarian lift. r221 is the oriented price p, r222 priority,
r223 maximum priority, r224 adjustment threshold, r225 distance,
r226..228 scratch, r229 edit flag. -/

def lift : List Op :=
  [.lit 226 1, .alu .lt 227 224 225, .alu .bxor 227 227 226,
   .alu .sub 228 224 225, .alu .mul 228 228 227, .alu .sub 221 221 228,
   .alu .add 227 223 226, .alu .mul 227 228 227, .alu .add 222 222 227,
   .lit 229 0]

structure LiftABI (s : State b) (v : Key) (top D d : Nat) : Prop where
  price : s.reg 221 = enc b v.p
  priority : s.reg 222 = word b v.t
  ceiling : s.reg 223 = word b top
  threshold : s.reg 224 = word b D
  distance : s.reg 225 = word b d

variable {v : Key} {top D d : Nat}

theorem lift_exact (h : LiftABI s v top D d)
    (hb : 1 < 2^b) (hD : D < 2^b) (hd : d < 2^b)
    (ht : v.t ≤ top) (hu : (D+1)*(top+1) ≤ 2^b)
    (hf : Fits b (liftBy top D d v).p) :
    let t := execute lift s
    let z := liftBy top D d v
    Exec (block lift) s 10 t ∧ t.mem = s.mem ∧
      dec (t.reg 221) = z.p ∧ (t.reg 222).val = z.t ∧
      (t.reg 229).val = z.edited.toNat ∧ (t.reg 228).val = D-d := by
  intro t z
  have hg : t.reg 228 = word b (D-d) := by
    change delta (word b 1) (s.reg 224) (s.reg 225) = _
    rw [h.threshold, h.distance, delta_correct hb hD hd]
  refine ⟨block_exec _ _, rfl, ?_, ?_, ?_, by rw [hg, word_exact (by omega)]⟩
  · change dec (Bin.eval .sub (s.reg 221) (t.reg 228)) = _
    rw [h.price, hg, ← enc_nat, sub]
    exact exact_decode hf
  · change (Bin.eval .add (s.reg 222) (Bin.eval .mul (t.reg 228)
      (Bin.eval .add (s.reg 223) (word b 1)))).val = _
    rw [h.priority, hg, h.ceiling]
    have hkey : priorityKey top (D-d) v.t < 2^b :=
      lt_of_lt_of_le (priorityKey_bound ht (Nat.sub_le D d)) hu
    have he : Bin.eval .add (word b v.t) (Bin.eval .mul (word b (D-d))
        (Bin.eval .add (word b top) (word b 1))) = word b (priorityKey top (D-d) v.t) := by
      apply Fin.ext
      simp only [Bin.eval, word_val, priorityKey, ← Nat.mul_mod, ← Nat.add_mod]
    rw [he, word_exact hkey]
    rfl
  · exact word_exact (by omega : 0 < 2^b)


/-- The right endpoint is stored negated, making the two applications of
`lift` literally identical bytecode, with one decoded sign flipped. -/
theorem adjust_exact {E : Type} {u : E → Int} {dist : E → Nat}
    (a : E) (rightSide : Bool)
    (h : LiftABI s v top D (dist a))
    (hs : v.p = if rightSide then -u a else u a)
    (hb : 1 < 2^b) (hD : D < 2^b) (hd : dist a < 2^b)
    (ht : v.t ≤ top) (hu : (D+1)*(top+1) ≤ 2^b)
    (hf : Fits b (liftBy top D (dist a) v).p) :
    let t := execute lift s
    Exec (block lift) s 10 t ∧
    (if rightSide then -dec (t.reg 221) else dec (t.reg 221)) =
      if rightSide then raisePrice u dist D a else lowerPrice u dist D a := by
  obtain ⟨code, _, value, _⟩ := lift_exact h hb hD hd ht hu hf
  refine ⟨code, ?_⟩
  rw [value]
  cases rightSide <;> simp [liftBy, hs, raisePrice, lowerPrice]
  omega

/-- Retire consumes an already chosen replacement priority in r223. -/
def retire : List Op :=
  [.lit 229 1, .alu .sub 221 221 229, .mov 222 223]

theorem retire_exact (hp : s.reg 221 = enc b v.p) (ht : s.reg 223 = word b top)
    (fit : Fits b (v.p-1)) (h : top < 2^b) (hb : 1 < 2^b) :
    let t := execute retire s
    let z := v.retire top
    Exec (block retire) s 3 t ∧ t.mem = s.mem ∧
      dec (t.reg 221) = z.p ∧ (t.reg 222).val = z.t ∧ (t.reg 229).val = z.edited.toNat := by
  intro t z
  refine ⟨block_exec _ _, rfl, ?_, ?_, word_exact hb⟩
  · change dec (Bin.eval .sub (s.reg 221) (word b 1)) = _
    rw [hp, ← enc_one, sub, exact_decode fit]
    rfl
  · change (s.reg 223).val = top
    exact (congrArg Fin.val ht).trans (word_exact h)

/-- A single polynomial allocation for the signed range. In particular
this covers simultaneous inputs and price differences and allows margin
for the signed recurrence and one-unit edits. -/
theorem fits_scratch {n q d k : Nat} {p : Program}
    (h : x.natAbs ≤ 4*(n+2)^k+1) :
    Fits (wordBits (Cold.factor p q d k) n) x := by
  let L := max d k + 4
  have hw : width p L n ≤ wordBits (Cold.factor p q d k) n := by
    apply (width_bounds p L n).2.trans
    unfold wordBits Cold.factor logUnit L
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hcap := (poly_fits p L n).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hbig : 32*(n+2)^k ≤ (n+2)^(L+1) := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 5)).trans
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by unfold L; omega)
  have hp : 0 < (n+2)^k := Nat.pow_pos (by omega)
  unfold Fits
  omega


/-- For a word u, the high bit is set iff doubling modulo 2^b makes it
strictly smaller. This avoids any width instruction or machine advice. -/
private theorem high_bit (u : Word b) :
    (Bin.eval .add u u).val < u.val ↔ dec u < 0 := by
  have hu := u.isLt
  unfold dec
  rw [Bin.eval, word_val]
  split
  · rw [Nat.mod_eq_of_lt (by omega : u.val+u.val < 2^b)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2^b ≤ u.val+u.val),
      Nat.mod_eq_of_lt (by omega : u.val+u.val-2^b < 2^b)]
    omega

def less : List Op :=
  [.alu .sub 225 221 222, .alu .add 226 225 225, .alu .lt 227 226 225]

theorem less_exact (hx : s.reg 221 = enc b x) (hy : s.reg 222 = enc b y)
    (hf : Fits b (x-y)) (hb : 1 < 2^b) :
    let t := execute less s
    Exec (block less) s 3 t ∧ t.mem = s.mem ∧
    (t.reg 227).val = if x < y then 1 else 0 := by
  intro t
  refine ⟨block_exec _ _, rfl, ?_⟩
  have h : t.reg 225 = enc b (x-y) := by
    change Bin.eval .sub (s.reg 221) (s.reg 222) = _
    rw [hx, hy, sub]
  change (Bin.eval .lt (Bin.eval .add (t.reg 225) (t.reg 225)) (t.reg 225)).val = _
  rw [h]
  change (word b (if (Bin.eval .add (enc b (x-y)) (enc b (x-y))).val < (enc b (x-y)).val then 1 else 0)).val = _
  simp only [high_bit, exact_decode hf, sub_neg]
  apply word_exact
  split <;> omega

end WMI.Signed

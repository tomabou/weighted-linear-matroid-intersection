import WMI.SearchCrossTape
import WMI.GXSupport

/-!
# Exact exchange masks, without an equality oracle

The field operand is the zero plane of the corrected field packet.
The availability plane includes the current target-consumption bit
and structural holes, **not** pair eligibility. The two price operands
are the same compact serials as in the static distance search. Each
lane must compare a basic with a free price. Two unrelated free
prices can collide in the serial scheme; the comparison used here
cannot do so, even for arbitrary negative prices.
-/
namespace WMI.Search.Cross.Filter
open WMI.RAM WMI.GX.Bits WMI.GX.Net.Lane

variable {b n p a k q d u w c da r : ℕ} {s t y : State b} {x : Word b}

theorem serial_test (z : Fin r → ℤ) (i : Fin r) (x : ℤ) :
    serial z (z i) = serial z x ↔ z i = x := by
  let h := radix r
  let S := WMI.GX.Net.Lane.table h z
  have pos : 0 < h := lt_of_le_of_lt (Nat.zero_le _) (radix_size r).1
  have hi : z i / h ∈ S := (WMI.GX.Net.Lane.keys h z i).1
  obtain ⟨li,ei⟩ := low_spec pos (z i)
  obtain ⟨lx,ex⟩ := low_spec pos x
  refine ⟨fun eq => ?_,congrArg (serial z)⟩
  change h*liftKey S (z i/h)+low h (z i) = h*liftKey S (x/h)+low h x at eq
  have we : liftKey S (z i/h) = liftKey S (x/h) := by
    have e := congrArg (· / h) eq
    rw [Nat.add_comm (_*_),Nat.add_comm (_*_),Nat.add_mul_div_left _ _ pos,
      Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt li,Nat.div_eq_of_lt lx,
      Nat.zero_add,Nat.zero_add] at e
    exact e
  rw [we] at eq
  have l := Nat.add_left_cancel eq
  rw [liftKey,ite_eq_left hi,liftKey] at we
  split at we
  · rw [(index_test hi).mp we] at ei
    omega
  · have := index_lt hi
    omega

def both (s : State b) (c : ℕ) (x : Word b) :=
  Support.live (Bin.eval .bxor (s.mem (word b c)) (s.mem (word b (c+1)))) x

def fold (s : State b) (c : ℕ) : ℕ → Word b → Word b
  | 0,x => x
  | w+1,x => fold s (c+2) w (both s c x)

def packet (s : State b) (a c w : ℕ) :=
  fold s (c+1) w (Support.live (s.mem (word b a)) (s.mem (word b c)))

theorem both_test (i : Fin b) :
    bit (both s c x) i = true ↔ bit x i = true ∧
      bit (s.mem (word b c)) i = bit (s.mem (word b (c+1))) i := by
  rw [both,Support.live_iff]
  simp only [bit,Bin.eval,word_val,Nat.testBit_mod_two_pow,Nat.testBit_xor,
    decide_eq_true i.isLt,Bool.true_and]
  cases (s.mem (word b c)).val.testBit i.val <;>
    cases (s.mem (word b (c+1))).val.testBit i.val <;> simp

theorem fold_test (i : Fin b) :
    bit (fold s c w x) i = true ↔ bit x i = true ∧ ∀ j < w,
      bit (s.mem (word b (c+2*j))) i = bit (s.mem (word b (c+2*j+1))) i := by
  induction w generalizing c x with
  | zero => simp [fold]
  | succ w ih =>
    rw [fold,ih,both_test]
    constructor
    · rintro ⟨⟨hx,zero⟩,tail⟩
      refine ⟨hx,?_⟩
      rintro (_|j) hj
      · exact zero
      · rw [show c+2*(j+1)=c+2+2*j by omega]
        exact tail _ (by omega)
    · rintro ⟨hx,h⟩
      refine ⟨⟨hx,h 0 (by omega)⟩,?_⟩
      intro j hj
      rw [show c+2+2*j=c+2*(j+1) by omega]
      exact h _ (by omega)

def Prices (s : State b) (c : ℕ) (lane : Fin b) (z : Fin r → ℤ)
    (j : Fin r) (price : ℤ) :=
  ∀ i < planes r,
    bit (s.mem (word b (c+1+2*i))) lane = (serial z (z j)).testBit i ∧
    bit (s.mem (word b (c+1+2*i+1))) lane = (serial z price).testBit i

theorem from_field {F : Type} [Zero F] {codec : WMI.Packed.Codec F}
    {base : Word b} {lane : Fin b} {value : F} {z : Fin r → ℤ} {j : Fin r} {price : ℤ}
    (addr : WMI.Packed.slot codec base 0 = word b a)
    (valueAt : WMI.Packed.Enc codec s base lane value)
    (prices : Prices s c lane z j price) :
    bit (packet s a c (planes r)) lane = true ↔
      bit (s.mem (word b c)) lane = true ∧ value ≠ 0 ∧ z j = price := by
  rw [packet,fold_test,←addr,Support.from_field _ _ _ _ valueAt,← serial_test]
  constructor
  · rintro ⟨⟨yes,nz⟩,eq⟩
    refine ⟨yes,nz,Nat.eq_of_testBit_eq ?_⟩
    intro i
    by_cases hi : i < planes r
    · rw [←(prices i hi).1,←(prices i hi).2,eq i hi]
    · have big := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow ((serial_small z (z j)).trans_le big),
        Nat.testBit_lt_two_pow ((serial_small z price).trans_le big)]
  · rintro ⟨yes,nz,eq⟩
    refine ⟨⟨yes,nz⟩,?_⟩
    intro i hi
    rw [(prices i hi).1,(prices i hi).2,eq]

end WMI.Search.Cross.Filter

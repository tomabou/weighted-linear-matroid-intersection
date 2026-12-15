import WMI.GXPlanes

/-!
# Mask a packet by equality of the distance and wave number

Inputs r110, r111 are distance and wave pointers, r113 the common
number of planes, r114 the not-yet-settled mask (zero in the unused
tail). Output r114 is its intersection with the equality bitmap.
This primitive is read-only in memory.
-/
namespace WMI.GX.Bits.Front
open WMI.RAM

variable {b p q w x y : Nat} {s t : State b} {i : Fin b}

def test : List Op := [
  .load 116 110,.load 117 111,.alu .bxor 116 116 117,
  .alu .band 116 116 114,.alu .bxor 114 116 114,
  .lit 115 1,.alu .add 110 110 115,.alu .add 111 111 115,.alu .sub 113 113 115]
def program := Cmd.loop 113 (block test)

structure Ready (s : State b) (p q w : Nat) : Prop where
  data : (s.reg 110).val = p
  threshold : (s.reg 111).val = q
  count : (s.reg 113).val = w
  space : p + w < 2^b
  spare : q + w < 2^b

theorem Ready.next (h : Ready s p q (w+1)) :
    Ready (execute test s) (p+1) (q+1) w := by
  obtain ⟨hd,ht,hc,hp,hq⟩ := h
  have hw : 1 < 2^b := by omega
  refine ⟨?_,?_,?_,by omega,by omega⟩
  · change (Bin.eval .add (s.reg 110) (word b 1)).val = _
    rw [Bin.eval,hd,word_exact hw,word_exact (by omega)]
  · change (Bin.eval .add (s.reg 111) (word b 1)).val = _
    rw [Bin.eval,ht,word_exact hw,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 113) (word b 1)).val = _
    rw [Bin.eval,hc,word_exact hw,show w+1+2^b-1=w+2^b by omega,
      word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem low (h : Ready s p q (w+1)) (l : Lane s p (w+1) i x) (r : Lane s q (w+1) i y) :
    bit ((execute test s).reg 114) i = true ↔
      bit (s.reg 114) i = true ∧ x.testBit 0 = y.testBit 0 := by
  let a := s.mem (s.reg 110)
  let c := s.mem (s.reg 111)
  rw [←lane_head l h.data,←lane_head r h.threshold]
  change bit (Bin.eval .bxor (Bin.eval .band (Bin.eval .bxor a c) (s.reg 114)) (s.reg 114)) i
    = true ↔ _ ∧ bit a i = bit c i
  simp only [bit,Bin.eval,word_val,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_and,
    decide_eq_true i.isLt,Bool.true_and]
  cases a.val.testBit i.val <;> cases c.val.testBit i.val <;>
    cases (s.reg 114).val.testBit i.val <;> decide

theorem high (l : Lane s p (w+1) i x) : Lane (execute test s) (p+1) w i (x/2) := by
  refine ⟨?_,?_⟩
  · have := l.1
    rw [Nat.pow_succ] at this
    omega
  · intro j hj
    rw [Nat.testBit_div_two,show p+1+j=p+(j+1) by omega]
    exact l.2 _ (Nat.succ_lt_succ hj)

theorem preserved (s : State b) (j : Reg) (hj : j.val < 110 ∨ 121 < j.val) :
    (execute test s).reg j = s.reg j := by
  have stepEq {v : Word b} {q : Reg} {u : State b} (hq : 110 ≤ q.val ∧ q.val ≤ 121) :
      (u.put q v).reg j = u.reg j := State.put_ne _ _ (by rintro rfl;omega)
  simp only [test,execute_cons,execute_nil,Op.exec]
  rw [stepEq (by decide),stepEq (by decide),stepEq (by decide),stepEq (by decide),
    stepEq (by decide),stepEq (by decide),stepEq (by decide),stepEq (by decide),
    stepEq (by decide)]

def Effect (s t : State b) (p q w : Nat) :=
  ∀ (i : Fin b) x y, Lane s p w i x → Lane s q w i y →
    (bit (t.reg 114) i = true ↔ bit (s.reg 114) i = true ∧ x = y)

theorem run (h : Ready s p q w) :
    ∃ t, Exec program s (11*w+1) t ∧ t.mem = s.mem ∧
      (∀ j : Reg, j.val < 110 ∨ 121 < j.val → t.reg j = s.reg j) ∧ Effect s t p q w := by
  induction w generalizing p q s with
  | zero =>
    have hz : s.reg 113 = word b 0 := by rw [←h.count,word_round]
    refine ⟨s,.stop hz,rfl,fun _ _ => rfl,?_⟩
    intro i x y l r
    have hx : x = 0 := by simpa using l.1
    have hy : y = 0 := by simpa using r.1
    simp [hx,hy]
  | succ w ih =>
    have hp : s.reg 113 ≠ word b 0 := by
      intro he
      have hn := h.count
      rw [he,word_val,Nat.zero_mod] at hn
      omega
    obtain ⟨t,e,m,fr,eff⟩ := ih h.next
    refine ⟨t,?_,m,fun j hj => (fr _ hj).trans (preserved s j hj),?_⟩
    · rw [show 11*(w+1)+1 = 1+test.length+1+(11*w+1) by
        have hc : test.length = 9 := rfl;omega]
      exact .more hp (block_exec _ _) e
    · intro i x y l r
      rw [eff _ _ _ (high l) (high r),low h l r,and_assoc]
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨he,hf⟩
        have hl := unbit x
        rw [he,hf,unbit] at hl
        exact hl.symm
      · rintro rfl
        exact ⟨rfl,rfl⟩

end WMI.GX.Bits.Front

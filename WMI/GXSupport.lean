import WMI.GXRowImage
import WMI.Packed

/-!
# Producing live nonzero masks from packed field words

Register 110 points at the first packed zero-symbol plane, 114 is its
stride (e.g. the fixed alphabet size). Register 111 and stride 115
select the availability words. Use stride zero for a constant broadcast.
Register 112 points at the mask arena. Both input regions are preserved.
-/
namespace WMI.GX.Net.Lane.Support
open WMI.GX.Bits WMI.RAM

variable {b a c p da dc k : ℕ} {s t : State b}

def code : List Op := [
  .load 116 110,.load 117 111,.alu .band 116 116 117,.alu .bxor 116 116 117,
  .store 112 116,.lit 118 1,.alu .add 110 110 114,.alu .add 111 111 115,
  .alu .add 112 112 118,.alu .sub 113 113 118]

def program := Cmd.loop 113 (block code)

def live (zero avail : Word b) := Bin.eval .bxor (Bin.eval .band zero avail) avail

theorem live_iff (x y : Word b) (i : Fin b) :
    bit (live x y) i = true ↔ bit y i = true ∧ bit x i ≠ true := by
  simp only [bit,live,Bin.eval,word_val,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_and,
    decide_eq_true i.isLt,Bool.true_and]
  cases x.val.testBit i.val <;> cases y.val.testBit i.val <;> decide

theorem from_field {K : Type} [Zero K] (codec : WMI.Packed.Codec K) (base : Word b)
    (i : Fin b) (x : K) (h : WMI.Packed.Enc codec s base i x) (y : Word b) :
    bit (live (s.mem (WMI.Packed.slot codec base 0)) y) i = true ↔ bit y i = true ∧ x ≠ 0 := by
  rw [live_iff]
  change _ ∧ ¬WMI.Packed.hit s (WMI.Packed.slot codec base 0) i ↔ _
  rw [h 0,show (0:K) = x ↔ x = 0 from eq_comm]

structure Ready (s : State b) (a c p da dc k : ℕ) : Prop where
  input : (s.reg 110).val = a
  avail : (s.reg 111).val = c
  dest : (s.reg 112).val = p
  count : (s.reg 113).val = k
  stepA : (s.reg 114).val = da
  stepC : (s.reg 115).val = dc
  spanA : a+k*da < 2^b
  spanC : c+k*dc < 2^b
  spanP : p+k < 2^b
  freeA : ∀ j < k, a+j*da < p ∨ p+k ≤ a+j*da
  freeC : ∀ j < k, c+j*dc < p ∨ p+k ≤ c+j*dc

theorem Ready.bump (h : Ready s a c p da dc (k+1)) :
    Ready (execute code s) (a+da) (c+dc) (p+1) da dc k := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hx,hy,hz,fa,fc⟩ := h
  rw [Nat.succ_mul] at hx hy
  have hw : 1 < 2^b := by omega
  refine ⟨?_,?_,?_,?_,h₄,h₅,by omega,by omega,by omega,?_,?_⟩
  · change (Bin.eval .add (s.reg 110) (s.reg 114)).val = _
    rw [Bin.eval,h₀,h₄,word_exact (by omega)]
  · change (Bin.eval .add (s.reg 111) (s.reg 115)).val = _
    rw [Bin.eval,h₁,h₅,word_exact (by omega)]
  · change (Bin.eval .add (s.reg 112) (word b 1)).val = _
    rw [Bin.eval,h₂,word_exact hw,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 113) (word b 1)).val = _
    rw [Bin.eval,h₃,word_exact hw,show k+1+2^b-1 = k+2^b by omega,
        word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · intro j hj
    have := fa (j+1) (by omega)
    rw [Nat.succ_mul] at this
    omega
  · intro j hj
    have := fc (j+1) (by omega)
    rw [Nat.succ_mul] at this
    omega

theorem step_hit (h : Ready s a c p da dc (k+1)) (m : Word b) :
    (execute code s).mem m = if m = word b p then
      live (s.mem (word b a)) (s.mem (word b c)) else s.mem m := by
  rw [←h.input,←h.avail,←h.dest,word_round,word_round,word_round]
  rfl

theorem step_guard (s : State b) (j : Reg) (hj : j.val < 110 ∨ 121 < j.val) :
    (execute code s).reg j = s.reg j := by
  have stepEq {v : Word b} {q : Reg} {u : State b} (hq : 110 ≤ q.val ∧ q.val ≤ 121) :
      (u.put q v).reg j = u.reg j := State.put_ne _ _ (by rintro rfl;omega)
  simp only [code,execute_cons,execute_nil,Op.exec]
  rw [stepEq (by decide),stepEq (by decide),stepEq (by decide),stepEq (by decide),
    stepEq (by decide),State.write_reg,stepEq (by decide),stepEq (by decide),
    stepEq (by decide),stepEq (by decide)]

theorem step_input (h : Ready s a c p da dc (k+1))
    {m : ℕ} (hm : m < 2^b) (hn : m < p ∨ p+(k+1) ≤ m) :
    (execute code s).mem (word b m) = s.mem (word b m) := by
  rw [step_hit h,ite_eq_right]
  intro he
  have hv := congrArg Fin.val he
  have := h.spanP
  rw [word_exact hm,word_exact (by omega)] at hv
  omega

theorem run (h : Ready s a c p da dc k) :
    ∃ t, Exec program s (12*k+1) t ∧ Frame s t p k ∧
      ∀ j < k, t.mem (word b (p+j)) =
        live (s.mem (word b (a+j*da))) (s.mem (word b (c+j*dc))) := by
  induction k generalizing s a c p with
  | zero =>
    have hz : s.reg 113 = word b 0 := by rw [←h.count,word_round]
    exact ⟨s,.stop hz,⟨by simp,by simp⟩,by simp⟩
  | succ k ih =>
    have hp : s.reg 113 ≠ word b 0 := by
      intro he
      have hn := h.count
      rw [he,word_val,Nat.zero_mod] at hn
      omega
    obtain ⟨t,e,fr,done⟩ := ih h.bump
    have hs := h.spanP
    have haddr : (word b p).val = p := word_exact (by omega)
    refine ⟨t,?_,⟨fun j hj => (fr.reg j hj).trans (step_guard s j hj),?_⟩,?_⟩
    · rw [show 12*(k+1)+1 = 1+code.length+1+(12*k+1) by
        have hc : code.length = 10 := rfl;omega]
      exact .more hp (block_exec _ _) e
    · intro m hm
      have ne : m ≠ word b p := by rintro rfl;omega
      rw [fr.mem _ (by omega),step_hit h,ite_eq_right ne]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero,fr.mem _ (by omega),step_hit h,ite_eq_left rfl]
        simp
      | succ j =>
        have hv : ∀ u v, u + v + j*v = u + (j+1)*v := by
          intro u v;rw [Nat.succ_mul];omega
        have ha : a+(j+1)*da < 2^b :=
          lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _) h.spanA
        have hc : c+(j+1)*dc < 2^b :=
          lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _) h.spanC
        rw [show p+(j+1) = p+1+j by omega,done j (by omega),hv a da,hv c dc,
          step_input h ha (h.freeA _ hj),step_input h hc (h.freeC _ hj)]

end WMI.GX.Net.Lane.Support

import WMI.GXFrontBits

/-!
# Read, retire and report one packet of the threshold frontier

The mutable area has one pair of words per packet. Cell 0 contains
the open set, cell 1 receives the current frontier. The register OR
of all the frontier words tests exhaustion with one branch.
-/
namespace WMI.GX.Bits.Front
open WMI.RAM

variable {b p q w a k x y : Nat} {s t : State b} {i : Fin b}

def setup : List Op := [.mov 110 100,.mov 111 101,.mov 113 106,.load 114 102]
def retire : List Op := [
  .lit 115 1,.load 116 102,.alu .bxor 116 116 114,.store 102 116,
  .alu .add 102 102 115,.store 102 114,.alu .add 102 102 115,
  .alu .bor 107 107 114,.alu .add 100 100 106,.alu .sub 109 109 115]
def iter := Cmd.seq (block setup) (.seq program (block retire))
def loop := Cmd.loop 109 iter

structure Args (s : State b) (p q a w k : Nat) : Prop where
  data : (s.reg 100).val = p
  time : (s.reg 101).val = q
  alive : (s.reg 102).val = a
  width : (s.reg 106).val = w
  count : (s.reg 109).val = k
  space : a + 2*k < 2^b
  dist : p + k*w ≤ a
  tensor : q + w ≤ a

structure Marked (s t : State b) (p q a w : Nat) : Prop where
  front : ∀ (i : Fin b) x y, Lane s p w i x → Lane s q w i y →
    (bit (t.mem (word b (a+1))) i = true ↔ bit (s.mem (word b a)) i = true ∧ x = y)
  pending : ∀ (i : Fin b) x y, Lane s p w i x → Lane s q w i y →
    (bit (t.mem (word b a)) i = true ↔ bit (s.mem (word b a)) i = true ∧ x ≠ y)

def Outside (s t : State b) (a k : Nat) :=
  (∀ j : Reg, j.val < 100 ∨ 121 < j.val → t.reg j = s.reg j) ∧
  ∀ m : Word b, m.val < a ∨ a+2*k ≤ m.val → t.mem m = s.mem m

def Guard (s t : State b) : Prop :=
  ∀ j : Reg, j.val < 110 ∨ 121 < j.val → t.reg j = s.reg j

theorem Args.enter (h : Args s p q a w (k+1)) :
    Ready (execute setup s) p q w ∧ Guard s (execute setup s) := by
  have ha := h.space
  have hd := h.dist
  have ht := h.tensor
  rw [Nat.succ_mul] at hd
  refine ⟨⟨h.data,h.time,h.width,by omega,by omega⟩,?_⟩
  intro j hj
  have erase {v : Word b} {u : Reg} {st : State b} (hr : 110 ≤ u.val ∧ u.val ≤ 121) :
      (st.put u v).reg j = st.reg j := State.put_ne _ _ (by rintro rfl;omega)
  simp only [setup,execute_cons,execute_nil,Op.exec]
  rw [erase (by decide),erase (by decide),erase (by decide),erase (by decide)]

theorem Guard.pref (h : Args s p q a w k) (g : Guard s t) : Args t p q a w k := by
  refine ⟨?_,?_,?_,?_,?_,h.space,h.dist,h.tensor⟩ <;> rw [g _ (by decide)]
  · exact h.data
  · exact h.time
  · exact h.alive
  · exact h.width
  · exact h.count

theorem Args.incr (h : Args t p q a w (k+1)) :
    Bin.eval .add (t.reg 102) (word b 1) = word b (a+1) := by
  have := h.space
  rw [Bin.eval,h.alive,word_exact (by omega : 1 < 2^b)]

theorem Args.next (h : Args t p q a w (k+1)) :
    Args (execute retire t) (p+w) q (a+2) w k := by
  have hd := h.dist
  rw [Nat.succ_mul] at hd
  have := h.space
  have ht := h.tensor
  have hw : 1 < 2^b := by omega
  refine ⟨?_,h.time,?_,h.width,?_,by omega,by omega,by omega⟩
  · change (Bin.eval .add (t.reg 100) (t.reg 106)).val = _
    rw [Bin.eval,h.data,h.width,word_exact (by omega)]
  · change (Bin.eval .add (Bin.eval .add (t.reg 102) (word b 1)) (word b 1)).val = _
    rw [h.incr,Bin.eval,word_exact hw,word_exact (by omega : a+1 < 2^b),word_exact (by omega)]
  · change (Bin.eval .sub (t.reg 109) (word b 1)).val = _
    rw [Bin.eval,h.count,word_exact hw,show k+1+2^b-1=k+2^b by omega,
      word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem Args.writes (h : Args t p q a w (k+1)) (m : Word b) :
    (execute retire t).mem m =
      if m = word b (a+1) then t.reg 114
      else if m = word b a then Bin.eval .bxor (t.mem (word b a)) (t.reg 114)
      else t.mem m := by
  rw [←h.incr,←h.alive,word_round]
  rfl

theorem Args.bit_or (h : Args t p q a w (k+1)) (i : Fin b) :
    bit ((execute retire t).reg 107) i = true ↔ bit (t.reg 107) i = true ∨
      bit ((execute retire t).mem (word b (a+1))) i = true := by
  rw [h.writes,ite_eq_left rfl]
  change bit (Bin.eval .bor (t.reg 107) (t.reg 114)) i = true ↔ _
  simp [bit,Bin.eval,Nat.testBit_mod_two_pow,Nat.testBit_or,i.isLt]

theorem Args.outside (h : Args t p q a w (k+1)) :
    Outside t (execute retire t) a 1 := by
  constructor
  · intro j hj
    have erase {v : Word b} {u : Reg} {st : State b} (hr : 100 ≤ u.val ∧ u.val ≤ 121) :
        (st.put u v).reg j = st.reg j := State.put_ne _ _ (by rintro rfl;omega)
    simp only [retire,execute_cons,execute_nil,Op.exec]
    rw [erase (by decide),erase (by decide),erase (by decide),erase (by decide),
      State.write_reg,erase (by decide),State.write_reg,erase (by decide),
      erase (by decide),erase (by decide)]
  · intro m hm
    have := h.space
    have ne (d : Nat) (hd : a ≤ d ∧ d < a+2) : m ≠ word b d := by
      rintro rfl
      rw [word_exact (by omega)] at hm
      omega
    rw [h.writes,ite_eq_right (ne _ (by omega)),ite_eq_right (ne _ (by omega))]

theorem Args.mark (h : Args t p q a w (k+1)) (hs : Args s p q a w (k+1)) (m : t.mem = s.mem)
    (ef : Effect (execute setup s) t p q w) :
    Marked s (execute retire t) p q a w := by
  have ne : word b a ≠ word b (a+1) := by
    have := h.space
    intro he
    have hv := congrArg Fin.val he
    rw [word_exact (by omega),word_exact (by omega)] at hv
    omega
  have testBit (i : Fin b) x y (l : Lane s p w i x) (r : Lane s q w i y) :
      bit (t.reg 114) i = true ↔ bit (s.mem (word b a)) i = true ∧ x = y := by
    rw [←hs.alive,word_round]
    exact ef _ _ _ l r
  constructor
  · intro i x y l r
    rw [h.writes,ite_eq_left rfl,testBit _ _ _ l r]
  · intro i x y l r
    rw [h.writes,ite_eq_right ne,ite_eq_left rfl,m]
    have hx := testBit _ _ _ l r
    have mix : bit (Bin.eval .bxor (s.mem (word b a)) (t.reg 114)) i =
        (bit (s.mem (word b a)) i ^^ bit (t.reg 114) i) := by
      simp [bit,Bin.eval,Nat.testBit_mod_two_pow,Nat.testBit_xor,i.isLt]
    rw [mix]
    cases h₁ : bit (s.mem (word b a)) i <;> cases h₂ : bit (t.reg 114) i <;>
      simp [h₁,h₂] at hx ⊢ <;> assumption

theorem one (h : Args s p q a w (k+1)) :
    ∃ t, Exec iter s (11*w+15) t ∧ Args t (p+w) q (a+2) w k ∧
      Outside s t a 1 ∧ Marked s t p q a w ∧
      ∀ i, bit (t.reg 107) i = true ↔ bit (s.reg 107) i = true ∨
        bit (t.mem (word b (a+1))) i = true := by
  obtain ⟨r,g⟩ := h.enter
  obtain ⟨u,e,m,gu,eff⟩ := run r
  have keep : Guard s u := fun j hj => (gu _ hj).trans (g _ hj)
  have hr := keep.pref h
  refine ⟨_,?_,hr.next,⟨fun j hj =>
    (hr.outside.1 _ hj).trans (keep _ (by omega)),fun j hj =>
    (hr.outside.2 _ hj).trans (congrFun m j)⟩,hr.mark h m eff,?_⟩
  · rw [show 11*w+15 = setup.length + (11*w+1+retire.length) by
      change 11*w+15 = 4+(11*w+1+10);omega]
    exact .seq (block_exec _ _) (.seq e (block_exec _ _))
  · intro i
    rw [hr.bit_or,keep _ (by decide)]

end WMI.GX.Bits.Front

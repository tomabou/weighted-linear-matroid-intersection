import WMI.GXReviseRows

/-!
# Strided packet stream for a static row

One loop supports the two orientations. A zero stride broadcasts a
serial, a stride of w advances by one packet. The threshold packet
and temporary arrays are reused. Each mask occupies exactly one word.
All array updates are in place. Registers 100..124 are local;
reinitialize before reusing any overlapping pivot/search ABI.
-/
namespace WMI.GX.Net.Lane.Stream
open WMI.GX.Bits WMI.RAM

variable {b w : ℕ} {s t : State b}

structure Plan (b w : ℕ) where
  count : ℕ
  mask : ℕ
  aStride : ℕ
  fStride : ℕ
  atP : ℕ → Reg → ℕ
  space : ∀ i ≤ count, ∀ u, Port u → atP i u + w < 2^b
  maskCap : mask + count < 2^b
  step : ∀ i < count, atP (i+1) 100 = atP i 100 + aStride ∧
      atP (i+1) 102 = atP i 102 + fStride ∧
      atP (i+1) 103 = atP i 103 + w ∧
      atP (i+1) 101 = atP i 101 ∧ atP (i+1) 104 = atP i 104 ∧ atP (i+1) 105 = atP i 105
  localSep : ∀ i < count, ∀ p q, Port p → Port q → p ≠ q →
      atP i p + w ≤ atP i q ∨ atP i q + w ≤ atP i p
  across : ∀ i < count, ∀ j < count, i ≠ j → ∀ p : Reg, 100 ≤ p.val → p.val ≤ 103 →
      ∀ u < w, Outside (atP i) w (atP j p+u)
  masks : ∀ i < count, ∀ j < count, Outside (atP i) w (mask+j)

structure Ready (L : Plan b w) (s : State b) (i : ℕ) : Prop where
  idx : i ≤ L.count
  basic : (s.reg 100).val = L.atP i 100
  time : (s.reg 101).val = L.atP i 101
  free : (s.reg 102).val = L.atP i 102
  out : (s.reg 103).val = L.atP i 103
  aux : (s.reg 104).val = L.atP i 104
  temp : (s.reg 105).val = L.atP i 105
  width : (s.reg 106).val = w
  mask : (s.reg 108).val = L.mask+i
  todo : (s.reg 109).val = L.count-i
  sa : (s.reg 122).val = L.aStride
  sf : (s.reg 123).val = L.fStride

def Preserved (s t : State b) : Prop :=
  ∀ p : Reg, p.val < 100 ∨ 124 < p.val → t.reg p = s.reg p

def fetch : Op := .load 107 108
def advance : List Op :=
  [.lit 124 1,.alu .add 100 100 122,.alu .add 102 102 123,.alu .add 103 103 106,
   .alu .add 108 108 124,.alu .sub 109 109 124]
def iteration := Cmd.seq (.op fetch) (.seq revise (block advance))
def rowsCode := Cmd.loop 109 iteration

variable {L : Plan b w} {i : ℕ}

theorem Ready.start (h : Ready L s i) (hi : i < L.count) :
    ABI (fetch.exec s) (L.atP i) w := by
  refine ⟨?_,h.width,L.space _ h.idx,L.localSep i hi⟩
  intro p hp
  have : p = 100 ∨ p = 101 ∨ p = 102 ∨ p = 103 ∨ p = 104 ∨ p = 105 := by
    unfold Port at hp
    rw [Fin.ext_iff,Fin.ext_iff,Fin.ext_iff,Fin.ext_iff,Fin.ext_iff,Fin.ext_iff]
    change p.val = 100 ∨ p.val = 101 ∨ p.val = 102 ∨ p.val = 103 ∨ p.val = 104 ∨ p.val = 105
    omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.basic
  · exact h.time
  · exact h.free
  · exact h.out
  · exact h.aux
  · exact h.temp

theorem Ready.keep (h : Ready L s i) (st : Stable (fetch.exec s) t (L.atP i) w) :
    Ready L t i := by
  refine ⟨h.idx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [st.regs _ (by decide)]
  · exact h.basic
  · exact h.time
  · exact h.free
  · exact h.out
  · exact h.aux
  · exact h.temp
  · exact h.width
  · exact h.mask
  · exact h.todo
  · exact h.sa
  · exact h.sf

private theorem inc {x y : Word b} {u v : ℕ} (hx : x.val = u) (hy : y.val = v)
    (h : u+v < 2^b) : (Bin.eval .add x y).val = u+v := by
  rw [Bin.eval,hx,hy,word_exact h]

theorem Ready.bump (h : Ready L s i) (hi : i < L.count) :
    Ready L (execute advance s) (i+1) := by
  obtain ⟨ha,hf,hz,ht,hx,hy⟩ := L.step i hi
  have hp := L.maskCap
  have hs := L.space (i+1) hi
  have hw : 1 < 2^b := by omega
  refine ⟨hi,?_,?_,?_,?_,?_,?_,h.width,?_,?_,h.sa,h.sf⟩
  · rw [ha]
    exact inc h.basic h.sa (by have := hs 100 (by decide);omega)
  · rw [ht]; exact h.time
  · rw [hf]
    exact inc h.free h.sf (by have := hs 102 (by decide);omega)
  · rw [hz]
    exact inc h.out h.width (by have := hs 103 (by decide);omega)
  · rw [hx]; exact h.aux
  · rw [hy]; exact h.temp
  · change (Bin.eval .add (s.reg 108) (word b 1)).val = _
    rw [inc h.mask (word_exact hw) (by omega)]
    omega
  · change (Bin.eval .sub (s.reg 109) (word b 1)).val = _
    rw [Bin.eval,word_exact hw,h.todo,show L.count-i+2^b-1 = L.count-(i+1)+2^b by omega,
      word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem survives (h : Stable (fetch.exec s) t (L.atP i) w) :
    Preserved s (execute advance t) := by
  intro p hp
  have ne (q : Reg) (hq : 100 ≤ q.val ∧ q.val ≤ 124) : p ≠ q := by rintro rfl;omega
  have stepEq {v : Word b} {q : Reg} {u : State b} (hq : 100 ≤ q.val ∧ q.val ≤ 124) :
      (u.put q v).reg p = u.reg p := State.put_ne _ _ (ne q hq)
  simp only [advance,execute_cons,execute_nil,Op.exec]
  rw [stepEq (by decide),stepEq (by decide),stepEq (by decide),stepEq (by decide),
    stepEq (by decide),stepEq (by decide),h.regs _ (by omega)]
  exact stepEq (by decide)

end WMI.GX.Net.Lane.Stream

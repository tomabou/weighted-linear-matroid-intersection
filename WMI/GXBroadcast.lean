import WMI.GXWriteLane

/-!
# Broadcast one scalar to every lane of a packet

A plane is the modular negation of the next bit of the scalar. Thus
the program has no load table and no word-width dependent literal.
The same loop produces wave timestamps and the serial of a row source.
-/
namespace WMI.GX.Bits.Broadcast
open WMI.RAM WMI.Packed.Rows

variable {b w p x : ℕ} {s t : State b}

def line : List Op :=
  [.lit 115 1,.lit 116 0,.alu .band 117 114 115,.alu .sub 117 116 117,
   .store 110 117,.alu .shr 114 114 115,.alu .add 110 110 115,.alu .sub 113 113 115]

def code := Cmd.loop 113 (block line)

structure Ready (s : State b) (p w x : ℕ) : Prop where
  addr : (s.reg 110).val = p
  size : (s.reg 113).val = w
  value : (s.reg 114).val = x
  fits : p+w < 2^b
  big : 1 < b

theorem Ready.next (h : Ready s p (w+1) x) :
    Ready (execute line s) (p+1) w (x/2) := by
  have hp := h.fits
  have hw := h.big.trans Nat.lt_two_pow_self
  refine ⟨?_,?_,?_,by omega,h.big⟩
  · change (Bin.eval .add (s.reg 110) (word b 1)).val = _
    rw [Bin.eval,h.addr,word_exact hw,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 113) (word b 1)).val = _
    rw [Bin.eval,h.size,word_exact hw,show w+1+2^b-1=w+2^b by omega,
      word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · change (Bin.eval .shr (s.reg 114) (word b 1)).val = _
    have hm : x < 2^b := h.value ▸ (s.reg 114).isLt
    rw [Bin.eval,h.value,word_exact hw,ite_eq_left h.big,Nat.shiftRight_eq_div_pow,
      word_exact (by simp;omega)]

def mask (u : Word b) := Bin.eval .sub (word b 0) (Bin.eval .band u (word b 1))

theorem head (h : Ready s p (w+1) x) (i : Fin b) :
    bit (mask (s.reg 114)) i = x.testBit 0 := by
  have hw := h.big.trans Nat.lt_two_pow_self
  have hs : x%2 < 2^b := (Nat.mod_lt _ (by decide : 0 < 2)).trans_le hw
  rw [bit,mask,Bin.eval,Bin.eval,h.value,word_exact hw,Nat.and_one_is_mod,
    word_exact hs,word_exact (by omega : 0 < 2^b),Nat.zero_add,Nat.testBit_zero x]
  rcases Nat.mod_two_eq_zero_or_one x with he|he
  · simp [he]
  · rw [he,word_exact (by omega),Nat.testBit_two_pow_sub_one]
    simp [i.isLt]

theorem written (s : State b) (a : Word b) :
    (execute line s).mem a = if a = s.reg 110 then mask (s.reg 114) else s.mem a := rfl

theorem run (h : Ready s p w x) (hx : x < 2^w) :
    ∃ t, Exec code s (10*w+1) t ∧ Frame s t p w ∧ ∀ i : Fin b, Lane t p w i x := by
  induction w generalizing s p x with
  | zero =>
    have hn : s.reg 113 = word b 0 := by rw [←h.size,word_round]
    exact ⟨s,.stop hn,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ => ⟨hx,by simp⟩⟩
  | succ w ih =>
    have hn : s.reg 113 ≠ word b 0 := by
      intro he
      have hv := h.size
      rw [he,word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨t,e,fr,l⟩ := ih h.next (by rw [Nat.pow_succ] at hx;omega)
    have run : Exec code s (10*(w+1)+1) t := by
      rw [show 10*(w+1)+1 = 1+line.length+1+(10*w+1) by
        have : line.length = 8 := rfl;omega]
      exact .more hn (block_exec _ _) e
    refine ⟨t,run,⟨?_,?_⟩,?_⟩
    · intro j hj
      have ne (r : Reg) (hr : 110 ≤ r.val ∧ r.val ≤ 121) : j ≠ r := by rintro rfl;omega
      apply saved run
      simp [saves,silent,code,line,block,ne 110 (by decide),ne 113 (by decide),
        ne 114 (by decide),ne 115 (by decide),ne 116 (by decide),ne 117 (by decide)]
    · intro a ha
      have := h.addr
      rw [fr.mem _ (by omega),written,ite_eq_right (by rintro rfl;omega)]
    · intro i
      have he : word b p = s.reg 110 := by rw [←h.addr,word_round]
      have hv : bit (t.mem (word b p)) i = x.testBit 0 := by
        have := h.fits
        rw [fr.mem _ (.inl (by rw [word_exact (by omega)];omega)),written,ite_eq_left he,head h]
      have he := consLane (l i) hv
      rw [unbit] at he
      exact he

end WMI.GX.Bits.Broadcast

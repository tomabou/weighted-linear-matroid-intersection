import WMI.GXReadLane

/-!
# Single-lane scatter on the distance planes

Only one bit per addressed word is replaced. The other lanes need
not hold well-formed numbers; their bit patterns survive exactly.
-/
namespace WMI.GX.Bits.Index
open WMI.RAM WMI.Packed.Rows

variable {b w p x y : ℕ} {s t : State b} {i j : Fin b}

def store : List Op := [
  .load 116 110,.lit 117 1,.alu .shl 118 117 111,.alu .band 119 116 118,
  .alu .bxor 116 116 119,.alu .band 119 114 117,.alu .shl 119 119 111,.alu .bor 116 116 119,
  .store 110 116,.alu .shr 114 114 117,.alu .add 110 110 117,.alu .sub 113 113 117]
def scatter := Cmd.loop 113 (block store)

def digit (v idx : Word b) := Bin.eval .shl (Bin.eval .band v (word b 1)) idx
def update (old v idx : Word b) :=
  let h := Bin.eval .shl (word b 1) idx
  Bin.eval .bor (Bin.eval .bxor old (Bin.eval .band old h)) (digit v idx)

theorem digit_bit (v idx : Word b) (hi : idx.val = i.val) (hw : 1 < 2^b) (j : Fin b) :
    bit (digit v idx) j = if j = i then v.val.testBit 0 else false := by
  simp only [digit,bit,Bin.eval,hi,ite_eq_left i.isLt,word_exact hw,word_val,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_and,decide_eq_true j.isLt,
    Bool.true_and]
  by_cases he : j=i
  · subst j
    simp [show 0 < b from Nat.zero_lt_of_lt i.isLt]
  · have hne : j.val ≠ i.val := fun hg => he (Fin.ext hg)
    by_cases h : j.val ≥ i.val
    · have hf : Nat.testBit 1 (j.val-i.val) = false := by
        apply Bool.eq_false_iff.mpr
        rw [Ne,Nat.testBit_one_eq_true_iff_self_eq_zero]
        omega
      simp [he,hf]
    · simp [h,he]

theorem update_bit (v idx old : Word b) (hi : idx.val = i.val) (hw : 1 < 2^b) (j : Fin b) :
    bit (update old v idx) j = if j = i then v.val.testBit 0 else bit old j := by
  have he : bit (Bin.eval .shl (word b 1) idx) j = decide (i.val=j.val) := by
    rw [bit,Bin.eval,hi,ite_eq_left i.isLt,word_exact hw,Nat.one_shiftLeft,
      word_val,Nat.testBit_mod_two_pow,Nat.testBit_two_pow,decide_eq_true j.isLt,Bool.true_and]
  have step (a d : Word b) : bit (Bin.eval .bor (Bin.eval .bxor old (Bin.eval .band old a)) d) j =
      ((bit old j ^^ (bit old j && bit a j)) || bit d j) := by
    simp [bit,Bin.eval,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_and,
      Nat.testBit_or,j.isLt]
  unfold update
  rw [step,he,digit_bit v idx hi hw]
  by_cases h : j = i
  · subst j
    simp
  · have hne : i.val ≠ j.val := fun ht => h (Fin.ext ht.symm)
    simp [h,hne]

theorem At.advance (h : At s p (w+1) i) (hv : (s.reg 114).val = x) :
    At (execute store s) (p+1) w i ∧ ((execute store s).reg 114).val = x/2 := by
  have hp := h.fits
  have hw := h.big.trans Nat.lt_two_pow_self
  refine ⟨⟨?_,h.idx,?_,by omega,h.big⟩,?_⟩
  · change (Bin.eval .add (s.reg 110) (word b 1)).val = _
    rw [Bin.eval,h.address,word_exact hw,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 113) (word b 1)).val = _
    rw [Bin.eval,h.count,word_exact hw,show w+1+2^b-1=w+2^b by omega,
      word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · change (Bin.eval .shr (s.reg 114) (word b 1)).val = _
    have hm : x < 2^b := hv ▸ (s.reg 114).isLt
    rw [Bin.eval,hv,word_exact hw,ite_eq_left h.big,Nat.shiftRight_eq_div_pow,
      word_exact (by simp;omega)]

theorem store_write (s : State b) (m : Word b) :
    (execute store s).mem m = if m = s.reg 110 then
      update (s.mem (s.reg 110)) (s.reg 114) (s.reg 111) else s.mem m := rfl

def Points (s t : State b) (p w : ℕ) (i : Fin b) (x : ℕ) : Prop :=
  ∀ d < w, ∀ j : Fin b, bit (t.mem (word b (p+d))) j =
    if j=i then x.testBit d else bit (s.mem (word b (p+d))) j

theorem untouched (z : Reg) (hz : z.val < 110 ∨ 121 < z.val) :
    saves z scatter = true := by
  have ne (u : Reg) (hu : 110 ≤ u.val ∧ u.val ≤ 121) : z ≠ u := by rintro rfl;omega
  simp [saves,silent,scatter,block,store,ne 110 (by decide),ne 113 (by decide),
    ne 114 (by decide),ne 116 (by decide),ne 117 (by decide),ne 118 (by decide),ne 119 (by decide)]

theorem write (h : At s p w i) (hv : (s.reg 114).val = x) :
    ∃ t, Exec scatter s (14*w+1) t ∧ Frame s t p w ∧ Points s t p w i x := by
  induction w generalizing p s x with
  | zero =>
    have hz : s.reg 113 = word b 0 := by rw [←h.count,word_round]
    exact ⟨s,.stop hz,⟨fun _ _ => rfl,fun _ _ => rfl⟩,by simp [Points]⟩
  | succ w ih =>
    have hp : s.reg 113 ≠ word b 0 := by
      intro he
      have hn := h.count
      rw [he,word_val,Nat.zero_mod] at hn
      omega
    obtain ⟨hh,hx⟩ := h.advance hv
    obtain ⟨t,e,fr,pts⟩ := ih hh hx
    have et : Exec scatter s (14*(w+1)+1) t := by
      rw [show 14*(w+1)+1 = 1+store.length+1+(14*w+1) by
        have hc : store.length = 12 := rfl;omega]
      exact .more hp (block_exec _ _) e
    have hg := h.address
    have hs := h.fits
    refine ⟨t,et,⟨fun j hj => saved et _ (untouched _ hj),?_⟩,?_⟩
    · intro m hm
      rw [fr.mem _ (by omega),store_write,ite_eq_right (by rintro rfl;omega)]
    · intro d hd j
      cases d with
      | zero =>
        rw [Nat.add_zero,fr.mem _ (.inl (by rw [word_exact (by omega)];omega)),
          store_write,show word b p = s.reg 110 by rw [←hg,word_round],ite_eq_left rfl,
          update_bit _ _ _ h.idx (h.big.trans Nat.lt_two_pow_self),hv]
      | succ d =>
        have ne : word b (p+1+d) ≠ s.reg 110 := by
          intro he
          have hv := congrArg Fin.val he
          rw [word_exact (by omega)] at hv
          omega
        rw [show p+(d+1)=p+1+d by omega,pts d (by omega),store_write,ite_eq_right ne,
          Nat.testBit_div_two]

theorem Points.hit (h : Points s t p w i x) (lt : x < 2^w) : Lane t p w i x :=
  ⟨lt,fun d hd => by rw [h d hd,ite_eq_left rfl]⟩

theorem Points.keep (h : Points s t p w i x) (ne : j ≠ i) (l : Lane s p w j y) :
    Lane t p w j y := ⟨l.1,fun d hd => by rw [h d hd,ite_eq_right ne,l.2 d hd]⟩

end WMI.GX.Bits.Index

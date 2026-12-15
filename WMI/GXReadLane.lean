import WMI.GXPlanes
import WMI.PackedRows

/-!
# Reading one scalar from a bit-sliced distance packet

Registers 110,111,113 are the pointer, bit index and number of
planes. The low-to-high loop accumulates in 114. Its arithmetic is
modular, hence the semantic result only needs to fit at the end.
-/
namespace WMI.GX.Bits.Index
open WMI.RAM WMI.Packed.Rows

variable {b w p x : ℕ} {s t : State b} {i : Fin b}

structure At (s : State b) (p w : ℕ) (i : Fin b) : Prop where
  address : (s.reg 110).val = p
  idx : (s.reg 111).val = i.val
  count : (s.reg 113).val = w
  fits : p+w < 2^b
  big : 1 < b

def beginRead : List Op := [.lit 114 0,.lit 115 1]
def load : List Op :=
  [.load 116 110,.alu .shr 116 116 111,.lit 117 1,.alu .band 116 116 117,
   .alu .mul 116 116 115,.alu .add 114 114 116,.alu .add 115 115 115,
   .alu .add 110 110 117,.alu .sub 113 113 117]
def fetch := Cmd.seq (block beginRead) (.loop 113 (block load))

theorem At.start (h : At s p w i) : At (execute beginRead s) p w i :=
  ⟨h.address,h.idx,h.count,h.fits,h.big⟩

theorem At.next (h : At s p (w+1) i) :
    At (execute load s) (p+1) w i := by
  have hp := h.fits
  have hw := h.big.trans Nat.lt_two_pow_self
  refine ⟨?_,h.idx,?_,by omega,h.big⟩
  · change (Bin.eval .add (s.reg 110) (word b 1)).val = _
    rw [Bin.eval,h.address,word_exact hw,word_exact (by omega)]
  · change (Bin.eval .sub (s.reg 113) (word b 1)).val = _
    rw [Bin.eval,h.count,word_exact hw,show w+1+2^b-1=w+2^b by omega,
      word_val,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem tail (l : Lane s p (w+1) i x) : Lane (execute load s) (p+1) w i (x/2) := by
  refine ⟨?_,?_⟩
  · have := l.1
    rw [Nat.pow_succ] at this
    omega
  · intro j hj
    rw [Nat.testBit_div_two,show p+1+j=p+(j+1) by omega]
    exact l.2 _ (Nat.succ_lt_succ hj)

theorem add (x y : ℕ) : Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.add_mod]

theorem mul (x y : ℕ) : Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,← Nat.mul_mod]

theorem low (h : At s p (w+1) i) (l : Lane s p (w+1) i x) :
    Bin.eval .band (Bin.eval .shr (s.mem (s.reg 110)) (s.reg 111)) (word b 1)
      = word b (x.testBit 0).toNat := by
  rw [←lane_head l h.address]
  have hw := h.big.trans Nat.lt_two_pow_self
  have ht : (s.mem (s.reg 110)).val >>> i.val < 2^b :=
    (Nat.shiftRight_le _ _).trans_lt (s.mem (s.reg 110)).isLt
  simp only [Bin.eval,h.idx,ite_eq_left i.isLt,word_exact hw,word_exact ht,Nat.and_one_is_mod]
  have hm := unbit ((s.mem (s.reg 110)).val >>> i.val)
  rw [Nat.testBit_shiftRight,Nat.add_zero] at hm
  unfold bit
  congr 1
  cases hx : (s.mem (s.reg 110)).val.testBit i.val <;> rw [hx] at hm <;>
    simp only [Bool.toNat_true,Bool.toNat_false] at * <;> omega

theorem load_step (h : At s p (w+1) i) (l : Lane s p (w+1) i x)
    {u v : ℕ} (hu : s.reg 114 = word b u) (hv : s.reg 115 = word b v) :
    (execute load s).reg 114 = word b (u + (x.testBit 0).toNat*v) ∧
    (execute load s).reg 115 = word b (v+v) := by
  constructor
  · change Bin.eval .add (s.reg 114) (Bin.eval .mul (Bin.eval .band
      (Bin.eval .shr (s.mem (s.reg 110)) (s.reg 111)) (word b 1)) (s.reg 115)) = _
    rw [low h l,hu,hv,mul,add]
  · change Bin.eval .add (s.reg 115) (s.reg 115) = _
    rw [hv,add]

theorem read_loop (h : At s p w i) (l : Lane s p w i x)
    {u v : ℕ} (hu : s.reg 114 = word b u) (hv : s.reg 115 = word b v) :
    ∃ t, Exec (.loop 113 (block load)) s (11*w+1) t ∧ t.mem = s.mem ∧
      t.reg 114 = word b (u+x*v) := by
  induction w generalizing p s x u v with
  | zero =>
    have hz : s.reg 113 = word b 0 := by rw [←h.count,word_round]
    have hx : x = 0 := by simpa using l.1
    exact ⟨s,.stop hz,rfl,by rw [hx,Nat.zero_mul,Nat.add_zero,hu]⟩
  | succ w ih =>
    have hp : s.reg 113 ≠ word b 0 := by
      intro he
      have hn := h.count
      rw [he,word_val,Nat.zero_mod] at hn
      omega
    obtain ⟨hw,hv⟩ := load_step h l hu hv
    obtain ⟨t,e,m,he⟩ := ih h.next (tail l) hw hv
    refine ⟨t,?_,m,?_⟩
    · rw [show 11*(w+1)+1 = 1+load.length+1+(11*w+1) by
        have hc : load.length = 9 := rfl;omega]
      exact .more hp (block_exec _ _) e
    · rw [he,show u+(x.testBit 0).toNat*v+(x/2)*(v+v)=u+x*v by
        calc
          _ = u+((x.testBit 0).toNat+2*(x/2))*v := by ring
          _ = _ := by rw [unbit]]

theorem read (h : At s p w i) (l : Lane s p w i x) :
    ∃ t, Exec fetch s (11*w+3) t ∧ t.mem = s.mem ∧ t.reg 114 = word b x ∧
      ∀ j : Reg, j.val < 110 ∨ 121 < j.val → t.reg j = s.reg j := by
  obtain ⟨t,e,m,he⟩ := read_loop h.start (x:=x) l (u:=0) (v:=1) rfl rfl
  have run : Exec fetch s (11*w+3) t := by
    rw [show 11*w+3 = beginRead.length+(11*w+1) by change 11*w+3 = 2+(11*w+1);omega]
    exact .seq (block_exec _ _) e
  refine ⟨t,run,m,by simpa using he,?_⟩
  intro j hj
  have ne (u : Reg) (hu : 110 ≤ u.val ∧ u.val ≤ 121) : j ≠ u := by rintro rfl;omega
  apply saved run
  simp [saves,silent,fetch,block,beginRead,load,ne 110 (by decide),ne 113 (by decide),
    ne 114 (by decide),ne 115 (by decide),ne 116 (by decide),ne 117 (by decide)]

end WMI.GX.Bits.Index

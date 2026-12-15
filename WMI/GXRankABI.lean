import WMI.GXKeys
import WMI.CostRadixSetup

/-!
# Runtime radix parameters for the lifted priorities

There are N endpoint records and B = 2^(1+floor(log₂ N)) buckets.
Workspace starts in register 242. Registers 240 and 241 retain the
key pointer and number of endpoints. The priorities will use eight
stable passes; neither the radix nor the list order is advice.
-/
namespace WMI.GX.Net.Physical.Book.Link.Rank
open WMI.RAM WMI.Cost WMI.Cost.Radix

variable {p a b n : ℕ} {s t : State b}

def region (p n : ℕ) : Radix.Layout := ⟨p,p+n,p+n+n,p+n+n+base n⟩
def last (p n : ℕ) := (region p n).keys+n

structure Bounds (b a p n : ℕ) : Prop where
  above : a+4*n ≤ p
  fits : last p n < 2^b
  span : baseBits n * 8 ≤ b

theorem Bounds.big (h : Bounds b a p n) : 1 < b := by
  have := h.span
  unfold baseBits at this
  omega

theorem Bounds.radix (h : Bounds b a p n) : base n < 2^b := by
  have hs := h.fits
  unfold last region at hs
  dsimp only at hs
  omega

theorem Bounds.room (h : Bounds b a p n) : Room (region p n) b n (base n) :=
  ⟨.inl le_rfl,Nat.le_add_right _ _,le_rfl,le_rfl,h.fits,Nat.two_pow_pos _,h.big.trans Nat.lt_two_pow_self⟩

theorem Bounds.cells (h : Bounds b a p n) : p+n+n+base n+n < 2^b := h.fits

def start : List Op := [.lit 201 1,.alu .shr 188 241 201,.lit 190 0]
def params : List Op := [.alu .add 190 190 201,.alu .shl 130 201 190,
  .mov 131 241,.mov 132 242,.alu .add 133 132 131,.alu .add 134 133 131,
  .alu .add 135 134 130,.lit 136 0,.alu .sub 137 130 201,.mov 138 201,.lit 139 0]
def initCode := Cmd.seq (block start) (.seq (.loop 188 (block Counter.shift)) (block params))

theorem addWord (b x y : ℕ) : Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

theorem timesWord (b x y : ℕ) : Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.mul_mod]

theorem nonzero {x : ℕ} (h : x < 2^b) (pos : 0 < x) : word b x ≠ word b 0 := by
  intro he
  have := congrArg Fin.val he
  rw [word_exact h,word_val,Nat.zero_mod] at this
  omega

theorem dec {x : ℕ} (h : x+1 < 2^b) :
    Bin.eval .sub (word b (x+1)) (word b 1) = word b x := by
  rw [Bin.eval,word_exact h,word_exact (by omega : 1 < 2^b)]
  exact Fin.ext (by rw [word_val,word_val,show x+1+2^b-1=x+2^b by omega,Nat.add_mod_right])

theorem params_ok (h : Bounds b a p n) (count : s.reg 241 = word b n)
    (loc : s.reg 242 = word b p) (bits : s.reg 190 = word b n.log2)
    (one : s.reg 201 = word b 1) :
    ABI (execute params s) (region p n) n (base n) 0 (base n-1) ∧
      (execute params s).reg 190 = word b (baseBits n) := by
  let t := execute params s
  have hb := h.big.trans Nat.lt_two_pow_self
  have hh : baseBits n < b := by have := h.span;have := h.big;omega
  have hd : t.reg 190 = word b (baseBits n) := by
    change Bin.eval .add (s.reg 190) (s.reg 201) = _
    rw [bits,one,addWord];rfl
  have he : t.reg 130 = word b (base n) := by
    change Bin.eval .shl (s.reg 201) (t.reg 190) = _
    rw [hd,one,Bin.eval,word_exact hb,word_exact (hh.trans Nat.lt_two_pow_self),
      ite_eq_left hh,Nat.one_shiftLeft];rfl
  have dst : t.reg 133 = word b (p+n) := by
    change Bin.eval .add (s.reg 242) (s.reg 241) = _
    rw [loc,count,addWord]
  have ctr : t.reg 134 = word b (p+n+n) := by
    change Bin.eval .add (t.reg 133) (s.reg 241) = _
    rw [dst,count,addWord]
  refine ⟨⟨he,count,loc,dst,ctr,?_,rfl,?_,one,rfl⟩,hd⟩
  · change Bin.eval .add (t.reg 134) (t.reg 130) = _
    rw [ctr,he,addWord];rfl
  · change Bin.eval .sub (t.reg 130) (s.reg 201) = _
    rw [he,one]
    have hc : base n - 1 + 1 = base n := Nat.sub_add_cancel (Nat.two_pow_pos _)
    simpa only [hc] using dec (b:=b) (x:=base n-1) (by rw [hc];exact h.radix)

theorem start_run (h : Bounds b a p n) (count : s.reg 241 = word b n)
    (loc : s.reg 242 = word b p) :
    ∃ t, Exec initCode s (4*n.log2+15) t ∧ ABI t (region p n) n (base n) 0 (base n-1) ∧
      t.reg 190 = word b (baseBits n) ∧ t.mem = s.mem := by
  have hn := (base_gt n).trans h.radix
  have hb := h.big
  have boot : Counter.Scanning (execute start s) n 0 := by
    refine ⟨rfl,rfl,?_⟩
    change Bin.eval .shr (s.reg 241) (word b 1) = _
    rw [count,Bin.eval,word_exact hn,word_exact (hb.trans Nat.lt_two_pow_self),
      ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one]
  obtain ⟨u,e,bits,mem⟩ := Counter.scan boot hb hn
  rw [Nat.zero_add] at bits
  obtain ⟨abi,raw⟩ := params_ok h ((preserved e (j:=241) (by decide)).trans count)
    ((preserved e (j:=242) (by decide)).trans loc) bits (preserved e (j:=201) (by decide))
  refine ⟨execute params u,?_,abi,raw,mem⟩
  rw [show 4*n.log2+15=start.length + (4*n.log2+1+params.length) by
    have : start.length = 3 := rfl
    have : params.length = 11 := rfl
    omega]
  exact .seq (block_exec _ _) (.seq e (block_exec _ _))

end WMI.GX.Net.Physical.Book.Link.Rank

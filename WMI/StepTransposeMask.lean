import WMI.StepTransposeBit

/-! This scan constructs the dyadic mask from the runtime tile size
and current stride in linear time. It writes no memory and needs no
precomputed bit mask or dimension-dependent instruction immediate. -/
namespace WMI.StepTranspose
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b L h : ℕ} {s t : State b}

def maskBegin : List Op := [.lit 45 0,.lit 47 0,.mov 48 42]
def maskItem : List Op :=
  [.alu .band 49 47 44,.alu .eq 49 49 56,.alu .shl 49 49 47,.alu .bor 45 45 49,
    .alu .add 47 47 46,.alu .sub 48 48 46]
def maskLoop : Cmd := .loop 48 (block maskItem)
def makeMask : Cmd := .seq (block maskBegin) maskLoop

structure Signals (s : State b) (h : ℕ) : Prop where
  dyad : s.reg 44 = word b (2^h)
  one : s.reg 46 = word b 1
  zero : s.reg 56 = word b 0

def MaskPrefix (s : State b) (L h p : ℕ) : Prop :=
  ∀ j<L, bit (s.reg 45) j = (decide (j<p) && !j.testBit h)

/-- When the row-counter bit is zero the scratch comparison word is 1,
not the field symbol that happens to encode zero. -/
theorem word_and_pow (h j : ℕ) (hf : 2^h < 2^b) (hj : j < 2^b) :
    Bin.eval .band (word b j) (word b (2^h)) =
      word b (if j.testBit h then 2^h else 0) := by
  unfold Bin.eval
  rw [word_exact hf,word_exact hj,and_singleton]

private theorem eq_word_zero (h j : ℕ) (hf : 2^h < 2^b) :
    Bin.eval .eq (word b (if j.testBit h then 2^h else 0)) (word b 0) =
      word b (if j.testBit h then 0 else 1) := by
  cases e : j.testBit h
  · simp [Bin.eval]
  · have hp : 0 < 2^h := Nat.two_pow_pos h
    have hz := word_exact (b:=b) (Nat.two_pow_pos b)
    change word b (if (word b (2^h)).val = (word b 0).val then 1 else 0) = _
    rw [word_exact hf,hz,ite_eq_right (by omega)]
    rfl

theorem maskLoop_exec {p k : ℕ} (A : Signals s h)
    (H : MaskPrefix s L h p)
    (idx : s.reg 47 = word b p) (rem : s.reg 48 = word b k)
    (dim : p+k=L) (fit : L≤b) (hstride : 2^h < b) :
    ∃ t, Exec maskLoop s (1+8*k) t ∧ MaskAt (t.reg 45) L h ∧ t.mem=s.mem := by
  induction k generalizing s p with
  | zero =>
    refine ⟨s,.stop rem,fun j hj => ?_,rfl⟩
    have hp : p=L := by omega
    simpa [hp,hj] using H j hj
  | succ k ih =>
    let u := execute maskItem s
    have pb : p < b := by omega
    have fp : p < 2^b := pb.trans Nat.lt_two_pow_self
    have fs : 2^h < 2^b := hstride.trans Nat.lt_two_pow_self
    have cb : k+1 < 2^b := (show k+1≤b by omega).trans_lt Nat.lt_two_pow_self
    have U : Signals u h := ⟨A.dyad,A.one,A.zero⟩
    have ui : u.reg 47 = word b (p+1) := by
      change Bin.eval .add (s.reg 47) (s.reg 46) = _
      rw [idx,A.one,wAdd]
    have ur : u.reg 48 = word b k := by
      change Bin.eval .sub (s.reg 48) (s.reg 46) = _
      rw [rem,A.one,wSub cb (by omega)]
      rfl
    have mask : u.reg 45 =
        Bin.eval .bor (s.reg 45) (Bin.eval .shl (word b (if p.testBit h then 0 else 1)) (word b p)) := by
      change Bin.eval .bor (s.reg 45) (Bin.eval .shl
        (Bin.eval .eq (Bin.eval .band (s.reg 47) (s.reg 44)) (s.reg 56)) (s.reg 47)) = _
      rw [idx,A.dyad,A.zero,word_and_pow h p fs fp,eq_word_zero h p fs]
    have Hu : MaskPrefix u L h (p+1) := by
      intro j hj
      have hjb := hj.trans_le fit
      rw [mask,bor_bit _ _ hjb,H _ hj,shl_bit _ pb hjb,bit_word ((Nat.sub_le _ _).trans_lt hjb)]
      have hb : (if p.testBit h then 0 else 1 : ℕ).testBit (j-p) =
          (decide (j-p=0) && !p.testBit h) := by
        have o : (1:ℕ).testBit (j-p) = decide (j-p=0) := by
          simpa [eq_comm] using (Nat.testBit_two_pow (n:=0) (m:=j-p))
        cases p.testBit h <;> simp [o]
      rw [hb]
      rcases lt_trichotomy j p with hl|he|hr
      · simp [hl,show ¬p≤j by omega,show j<p+1 by omega]
      · subst j; simp
      · simp [show ¬j<p by omega,show j-p≠0 by omega,show ¬j<p+1 by omega]
    obtain ⟨t,run,ok,mem⟩ := ih U Hu ui ur (by omega) 
    refine ⟨t,?_,ok,mem⟩
    rw [show 1+8*(k+1) = 1+maskItem.length+1+(1+8*k) by simp [maskItem];omega]
    exact .more (rem ▸ wNonzero cb (by omega)) (block_exec _ _) run

theorem makeMask_exec (A : Signals s h) (Z : s.reg 42 = word b L)
    (fit : L≤b) (hstride : 2^h<b) :
    ∃ t, Exec makeMask s (4+8*L) t ∧ MaskAt (t.reg 45) L h ∧ t.mem=s.mem := by
  let u := execute maskBegin s
  have A' : Signals u h := ⟨A.dyad,A.one,A.zero⟩
  have P : MaskPrefix u L h 0 := by intro j hj; change bit (word b 0) j = _; simp [bit]
  obtain ⟨t,run,M,frame⟩ := maskLoop_exec A' P rfl Z (by simp) fit hstride
  refine ⟨t,?_,M,frame⟩
  rw [show 4+8*L=3+(1+8*L) by omega]
  exact .seq (block_exec _ _) run

theorem mask_saves (z : Reg) (h : z ≠ 45 ∧ z ≠ 47 ∧ z ≠ 48 ∧ z ≠ 49) :
    Rows.saves z makeMask = true := by
  simp [makeMask,maskBegin,maskLoop,maskItem,block,Rows.saves,Rows.silent,h.1,h.2.1,h.2.2.1,h.2.2.2]

end WMI.StepTranspose

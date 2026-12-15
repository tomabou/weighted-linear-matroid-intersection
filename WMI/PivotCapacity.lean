import WMI.PivotBankFlush

/-! # Charged division-free computation of the block capacity -/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {b r j k : ℕ} {s t : State b}

def limitStart : List Op :=
  [.lit 235 1,.lit 238 1,.alu .lt 237 234 235,.alu .bxor 237 237 238]

def limitStep : List Op :=
  [.alu .add 235 235 238,.alu .mul 236 235 235,
    .alu .lt 237 234 236,.alu .bxor 237 237 238]

def limitCode : Cmd := .seq (block limitStart) (.loop 237 (block limitStep))

def LimitReady (s : State b) (r j : ℕ) : Prop :=
  s.reg 234=word b r ∧ s.reg 235=word b j ∧ s.reg 238=word b 1 ∧
    s.reg 237=word b (if j*j≤r then 1 else 0)

private theorem invert (x y : ℕ) (hf₀ : x<2^b) (hf₁ : y<2^b) (hf₂ : 1<2^b) :
    Bin.eval .bxor (Bin.eval .lt (word b x) (word b y)) (word b 1) =
      word b (if y≤x then 1 else 0) := by
  change word b ((word b (if (word b x).val < (word b y).val then 1 else 0)).val ^^^ (word b 1).val) = _
  rw [word_exact hf₀,word_exact hf₁,word_exact hf₂]
  by_cases h : x<y
  · rw [ite_eq_left h,ite_eq_right (Nat.not_le_of_lt h),word_exact hf₂]
    rfl
  · rw [ite_eq_right h,ite_eq_left (Nat.le_of_not_gt h),word_exact (Nat.zero_lt_of_lt hf₂)]
    rfl

private theorem advance (H : LimitReady s r j) (hf₀ : r<2^b) (hf₂ : 1<2^b)
    (f : (j+1)*(j+1)<2^b) :
    LimitReady (execute limitStep s) r (j+1) ∧ (execute limitStep s).mem=s.mem := by
  obtain ⟨hr,hj,ho,hflag⟩ := H
  refine ⟨⟨hr,?_,ho,?_⟩,rfl⟩
  · change Bin.eval .add (s.reg 235) (s.reg 238)=_
    rw [hj,ho,wAdd]
  · change Bin.eval .bxor (Bin.eval .lt (s.reg 234)
      (Bin.eval .mul (Bin.eval .add (s.reg 235) (s.reg 238))
        (Bin.eval .add (s.reg 235) (s.reg 238)))) (s.reg 238)=_
    rw [hr,hj,ho,wAdd,wMul,invert _ _ hf₀ f hf₂]

private theorem limitLoop (H : LimitReady s r j) (hj : 0<j)
    (hk : j+k=Nat.sqrt r+1) (fit : (r+1)*(r+1)<2^b) :
    ∃ t, Exec (.loop 237 (block limitStep)) s (1+6*k) t ∧
      t.reg 235=word b (Nat.sqrt r+1) ∧ t.mem=s.mem := by
  induction k generalizing s j with
  | zero =>
    have jg : Nat.sqrt r<j := by omega
    have hl : ¬ j*j≤r := by
      intro le
      exact (Nat.not_le_of_lt jg) (Nat.le_sqrt.mpr le)
    have hflag : s.reg 237=word b 0 := by rw [H.2.2.2,ite_eq_right hl]
    exact ⟨s,.stop hflag,by simpa [Nat.add_zero] using H.2.1.trans (congrArg (word b) hk),rfl⟩
  | succ k ih =>
    have jg : j≤Nat.sqrt r := by omega
    have hl : j*j≤r := Nat.le_sqrt.mp jg
    have h1 : 1<2^b := (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r))).trans_lt fit
    have hm : r≤(r+1)*(r+1) :=
      (Nat.le_succ r).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hg : s.reg 237≠word b 0 := by
      rw [H.2.2.2,ite_eq_left hl]
      exact wNonzero h1 (by decide)
    have bound : (j+1)*(j+1)<2^b :=
      (Nat.mul_le_mul (by have := Nat.sqrt_le_self r; omega)
        (by have := Nat.sqrt_le_self r; omega)).trans_lt fit
    have hStep := advance H (hm.trans_lt fit) h1 bound
    obtain ⟨t,he,hr,ht⟩ := ih hStep.1 (by omega) (by omega)
    refine ⟨t,?_,hr,ht.trans hStep.2⟩
    rw [show 1+6*(k+1)=1+limitStep.length+1+(1+6*k) by simp [limitStep];omega]
    exact .more hg (block_exec _ _) he

theorem limit_exec (h : s.reg 234=word b r) (fit : (r+1)*(r+1)<2^b) :
    ∃ t, Exec limitCode s (5+6*Nat.sqrt r) t ∧
      t.reg 235=word b (Cost.blockSize r) ∧ t.mem=s.mem := by
  have h1 : 1<2^b := (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos r))).trans_lt fit
  have hm : r≤(r+1)*(r+1) :=
    (Nat.le_succ r).trans (Nat.le_mul_of_pos_right _ (by omega))
  let u := execute limitStart s
  have hU : LimitReady u r 1 := by
    refine ⟨h,rfl,rfl,?_⟩
    change Bin.eval .bxor (Bin.eval .lt (s.reg 234) (word b 1)) (word b 1) = _
    rw [h,invert _ _ (hm.trans_lt fit) h1 h1]
  obtain ⟨t,ex,ht,hm⟩ := limitLoop hU (by decide) (Nat.add_comm 1 _) fit
  refine ⟨t,?_,ht,hm⟩
  rw [show 5+6*Nat.sqrt r=limitStart.length+(1+6*Nat.sqrt r) by simp [limitStart];omega]
  exact .seq (block_exec _ _) ex

theorem limit_saves (x : Reg) (h : x.val<235 ∨ 238<x.val) :
    Rows.saves x limitCode=true := by
  have ne (v : Reg) (hv : 235≤v.val ∧ v.val≤238) : x≠v := by
    intro eq; subst v; omega
  simp [limitCode,limitStart,limitStep,block,Rows.saves,Rows.silent,
    ne 235 (by decide),ne 236 (by decide),ne 237 (by decide),ne 238 (by decide)]

end WMI.PivotCache.Bank


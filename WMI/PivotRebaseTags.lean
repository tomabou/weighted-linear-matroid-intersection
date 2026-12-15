import WMI.PivotOpen

/-!
# Reset both pairs of slot maps from the dimension header

The numerical cache is already transformed. The initial map program does
not read the original matrix cells, only the two dimension words; prove
that weaker precondition directly so it can be rerun at every new digit.
-/
namespace WMI.PivotCache.Rebase.Tags
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.SlotsInit WMI.PivotCache.Labels
variable {b r n : ℕ} {s : State b}

structure Size (s : State b) (r n : ℕ) : Prop where
  rows : s.mem (word b 0) = word b r
  cols : s.mem (word b 1) = word b n

theorem from_header (H : Size s r n) : Seed.Cursor (execute start s) 0 0 r n := by
  let t := execute start s
  obtain ⟨h₀,h₁⟩ := H
  have hw : Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)) = word b (n+r) := by
    rw [h₀,h₁,wAdd]
  have hx : t.reg 207 = word b (Cold.scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))) = _
    rw [h₀,h₁,wMul,wAdd,wAdd,wAdd]; rfl
  have hl : t.reg 95 = word b (first r n) := by
    change Bin.eval .add (Bin.eval .add (t.reg 207)
      (Bin.eval .mul (word b 11) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)))))
      (Bin.eval .mul (word b 13) (s.mem (word b 0))) = _
    rw [hx,hw,h₀,wMul,wMul,wAdd,wAdd]; rfl
  have hn : t.reg 91 = word b (cols r n) := by
    change Bin.eval .add (s.mem (word b 0)) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0))) = _
    rw [hw,h₀,wAdd]
  refine ⟨rfl,rfl,hn,h₀,hn,rfl,?_,?_⟩
  · simpa only [loc,Nat.zero_mul,Nat.add_zero] using hl
  · change Bin.eval .add (t.reg 95) (Bin.eval .mul (s.mem (word b 0)) (t.reg 91)) = _
    rw [hl,hn,h₀,wMul,wAdd]
    simp only [loc,Nat.zero_mul,Nat.add_zero,second]

theorem addresses (side : Bool) (H : Size s r n) :
    let t := execute (select side) s
    t.reg 100 = word b (SlotsInit.index side r n) ∧ t.reg 101 = word b (inv side r n) ∧
      t.reg 102 = word b r ∧ t.reg 91 = word b (cols r n) ∧
      t.reg 94 = word b 1 ∧ t.mem = s.mem := by
  intro t
  let v := execute start s
  have C := from_header H
  have hw : v.reg 91 = word b (cols r n) := C.width
  have hr' : v.reg 92 = word b r := C.rows
  have hd : v.reg 96 = word b (second r n) := by
    simpa only [loc,Nat.zero_mul,Nat.add_zero] using C.rhs
  have ht : t = execute (anchors side) v := execute_append _ _ _
  have h₁ : t.reg 100 = word b (SlotsInit.index side r n) := by
    rw [ht]
    change Bin.eval .add (Bin.eval .add (v.reg 96) (Bin.eval .mul (v.reg 92) (v.reg 91)))
      (Bin.eval .mul (word b (if side then 2 else 0)) (v.reg 91)) = _
    rw [hd,hw,hr',wMul,wMul,wAdd,wAdd]
    rfl
  refine ⟨h₁,?_,?_,?_,?_,?_⟩
  · have : t.reg 101 = Bin.eval .add (t.reg 100) (v.reg 91) := by rw [ht];rfl
    rw [this,h₁,hw,wAdd]; rfl
  · rw [ht]; exact hr'
  · rw [ht]; exact hw
  · rw [ht]; exact C.one
  · rw [ht];rfl

theorem cursor (side : Bool) (H : Size s r n) (hr : 0 < r)
    (fit : limit r n < 2^b) :
    SlotsInit.Cursor (execute (launch side) s) (SlotsInit.index side r n) r (n+r) 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := addresses side H
  rw [launch,execute_append]
  refine ⟨h₁,h₂,h₃,?_,h₅,rfl,h₄⟩
  change Bin.eval .sub ((execute (select side) s).reg 91)
    ((execute (select side) s).reg 102) = _
  rw [h₃,h₄,wSub (Seed.space hr fit).2.2.1 (by unfold cols;omega)]
  rw [cols,Nat.add_sub_cancel_left]

theorem initialized (side : Bool) (H : Size s r n)
    (hr : 0 < r) (fit : stop r n < 2^b) :
    ∃ t k, Exec (init side) s k t ∧ k ≤ 35+12*cols r n ∧
      Load.Outside s t (SlotsInit.index side r n) (2*cols r n) ∧
      Labels.Image t (SlotsInit.index side r n) (inv side r n) (order r (n+r)) := by
  have hf : limit r n < 2^b := by unfold stop at fit;omega
  have h := (bounds side r n).2.trans fit.le
  have P : Partial s (execute (launch side) s) (SlotsInit.index side r n) r (n+r) 0 := by
    refine ⟨by intro j hj;omega,?_⟩
    intro x _
    rw [launch,execute_append]
    exact congrFun (addresses side H).2.2.2.2.2 x
  obtain ⟨t,k,he,hk,pt⟩ := SlotsInit.scan (cursor side H hr hf) P (Nat.zero_add _) h
  refine ⟨t,34+k,.seq (block_exec _ _) he,?_,pt.frame,⟨le_rfl,?_⟩,?_,?_⟩
  · unfold cols;omega
  · change SlotsInit.index side r n+cols r n+cols r n ≤ _
    omega
  · intro x
    rw [SlotsInit.val]
    exact (pt.past _ (slot_lt x)).1
  · intro x
    rw [SlotsInit.val]
    exact (pt.past _ (slot_lt x)).2

theorem maps (H : Size s r n) (hr : 0 < r) (hn : r ≤ n) (fit : stop r n < 2^b) :
    ∃ t k, Exec both s k t ∧ k ≤ 142*(r*n) ∧
      (∀ x : Word b, x.val < limit r n ∨ stop r n ≤ x.val → t.mem x = s.mem x) ∧
      ∀ side, Labels.Image t (SlotsInit.index side r n) (inv side r n) (order r (n+r)) := by
  obtain ⟨v,j,hv,hj,hf,A⟩ := initialized false H hr fit
  have lo : 1 < limit r n := by unfold limit second first; omega
  have h₀ := bounds false r n
  have h₁ := bounds true r n
  have T : Size v r n := by
    unfold stop at fit
    constructor
    · rw [hf _ (Or.inl (by rw [word_exact (by omega)];omega)), H.rows]
    · rw [hf _ (Or.inl (by rw [word_exact (by omega)];omega)), H.cols]
  obtain ⟨w,k,hw,hk,ht,B⟩ := initialized true T hr fit
  refine ⟨w,j+k,.seq hv hw,?_,?_,?_⟩
  · have hm : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
    unfold Seed.cols at hj hk
    omega
  · intro x hx
    rw [ht _ (by omega),hf _ (by omega)]
  · intro side
    cases side
    · exact keep A ht
    · exact B

end WMI.PivotCache.Rebase.Tags

import WMI.CostReducedFits
import WMI.PivotSlotsInit

/-! Header-driven View and scalar slot-map boot for compact width k,
including k<r and k=0. The instructions are the existing View/Seed
and SlotsInit code; only their input proof has been generalized. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.Packed.Walk
open WMI.Cost.Wide WMI.PivotCache
open scoped Matrix
noncomputable section

variable {F : Type} [Field F] {q b r n d k : ℕ} {a : Problem F r n} {e : F ≃ Fin q}
variable {s t : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

omit [Field F] in
theorem seed_cursor (h₀ : s.mem (word b 0)=word b r) (h₁ : s.mem (word b 1)=word b k) :
    Seed.Cursor (execute Seed.start s) 0 0 r k := by
  let u := execute Seed.start s
  have W : Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0))=word b (k+r) := by
    rw [h₁,h₀,wAdd]
  have p : u.reg 207=word b (scratch r k) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))=_
    rw [h₀,h₁,wMul,wAdd,wAdd,wAdd];rfl
  have L : u.reg 95=word b (Seed.first r k) := by
    change Bin.eval .add (Bin.eval .add (u.reg 207)
      (Bin.eval .mul (word b 11) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)))))
      (Bin.eval .mul (word b 13) (s.mem (word b 0)))=_
    rw [p,W,h₀,wMul,wMul,wAdd,wAdd];rfl
  have K : u.reg 91=word b (Seed.cols r k) := by
    change Bin.eval .add (s.mem (word b 0)) (Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)))=_
    rw [W,h₀,wAdd]
  refine ⟨rfl,rfl,K,h₀,K,rfl,?_,?_⟩
  · simpa only [Seed.loc,Nat.zero_mul,Nat.add_zero] using L
  · change Bin.eval .add (u.reg 95) (Bin.eval .mul (s.mem (word b 0)) (u.reg 91))=_
    rw [L,K,h₀,wMul,wAdd]
    simp only [Seed.loc,Nat.zero_mul,Nat.add_zero,Seed.second]

omit [Field F] in
theorem positioned {j : Seed.Label r k} {i : Fin r}
    (h₀ : s.mem (word b 0)=word b r) (h₁ : s.mem (word b 1)=word b k)
    (hs : Slots.base r k+10*r<2^b)
    (hi : s.reg 209=word b i.val) (hj : s.reg 210=word b (Boot.idx j)) :
    View.Look (execute View.start s) i j := by
  have hp := (Slots.space hs).1
  have lt := Boot.idx_lt j
  refine ⟨hi,hj,h₀,h₁,?_,?_,?_⟩
  · change Bin.eval .add (word b 2) (s.mem (word b 1))=_
    rw [h₁,wAdd];rfl
  · change Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))=_
    rw [h₁,h₀,wAdd,wMul,wAdd];rfl
  · change Bin.eval .lt (s.reg 210) (s.mem (word b 1))=_
    rw [hj,h₁,Bin.eval,word_exact (by omega : Boot.idx j<2^b),word_exact (by omega : k<2^b)]

theorem compact_entry (ha : a.admissible d) (H : FirstImage s e a d lab (firstScale a d keep ha))
    (hs : Slots.base r keep.card+10*r<2^b) (hq : q≤2^b)
    (i : Fin r) (j : (Kept keep ⊕ Fin r) ⊕ Fin r)
    (hi : s.reg 209=word b i.val) (hj : s.reg 210=word b (slot lab j)) :
    ∃ t n, Exec (View.code e) s n t ∧ n≤20 ∧ t.mem=s.mem ∧
      (t.reg 212).val=(e ((firstScale a d keep ha).initial.A₀ i j)).val ∧
      (t.reg 213).val=(e ((firstScale a d keep ha).initial.A₁ i j)).val := by
  let l := Sum.map (physical lab) id j
  have L : View.Look (execute View.start s) i l := positioned H.raw.input.h₀ H.raw.input.h₁ hs hi hj
  obtain ⟨n,t,E,N,mem,L,R⟩ := View.read e L hs hq
  exact ⟨t,_,.seq (block_exec _ _) E,by change 10+n≤20;omega,mem,
    L.trans (H.matrix i j).1,R.trans (H.matrix i j).2⟩

omit [Field F] in
theorem slot_addresses (side : Bool) (h₀ : s.mem (word b 0)=word b r)
    (h₁ : s.mem (word b 1)=word b k) :
    let t := execute (SlotsInit.select side) s
    t.reg 100=word b (SlotsInit.index side r k) ∧ t.reg 101=word b (SlotsInit.inv side r k) ∧
    t.reg 102=word b r ∧ t.reg 91=word b (Seed.cols r k) ∧ t.reg 94=word b 1 ∧ t.mem=s.mem := by
  intro t
  let v := execute Seed.start s
  have C := seed_cursor h₀ h₁
  have U : v.reg 96=word b (Seed.second r k) := by simpa only [Seed.loc,Nat.zero_mul,Nat.add_zero] using C.rhs
  have E : t=execute (SlotsInit.anchors side) v := execute_append _ _ _
  have T : t.reg 100=word b (SlotsInit.index side r k) := by
    rw [E]
    change Bin.eval .add (Bin.eval .add (v.reg 96) (Bin.eval .mul (v.reg 92) (v.reg 91)))
      (Bin.eval .mul (word b (if side then 2 else 0)) (v.reg 91))=_
    rw [U,C.rows,C.width,wMul,wMul,wAdd,wAdd]
    rfl
  refine ⟨T,?_,?_,?_,?_,?_⟩
  · have B : t.reg 101=Bin.eval .add (t.reg 100) (v.reg 91) := by rw [E];rfl
    rw [B,T,C.width,wAdd];rfl
  · rw [E];exact C.rows
  · rw [E];exact C.width
  · rw [E];exact C.one
  · rw [E];rfl

omit [Field F] in
theorem compact_map (side : Bool) (h₀ : s.mem (word b 0)=word b r)
    (h₁ : s.mem (word b 1)=word b k) (fit : SlotsInit.stop r k<2^b) :
    ∃ t n, Exec (SlotsInit.init side) s n t ∧ n≤35+12*Seed.cols r k ∧
      Load.Outside s t (SlotsInit.index side r k) (2*Seed.cols r k) ∧
      Labels.Image t (SlotsInit.index side r k) (SlotsInit.inv side r k) (SlotsInit.order r (k+r)) := by
  obtain ⟨a,b',c,d,e',mem⟩ := slot_addresses side h₀ h₁
  have size := (SlotsInit.bounds side r k).2.trans fit.le
  have count : Seed.cols r k<2^b := by unfold SlotsInit.stop at fit;omega
  let u := execute (SlotsInit.launch side) s
  have C : SlotsInit.Cursor u (SlotsInit.index side r k) r (k+r) 0 := by
    unfold u SlotsInit.launch
    rw [execute_append]
    refine ⟨a,b',c,?_,e',rfl,d⟩
    change Bin.eval .sub ((execute (SlotsInit.select side) s).reg 91)
      ((execute (SlotsInit.select side) s).reg 102)=_
    rw [d,c,wSub count (by unfold Seed.cols;omega)]
    rw [Seed.cols,Nat.add_sub_cancel_left]
  have P : SlotsInit.Partial s u (SlotsInit.index side r k) r (k+r) 0 := by
    refine ⟨fun _ n => False.elim (Nat.not_lt_zero _ n),?_⟩
    intro z _
    unfold u SlotsInit.launch
    rw [execute_append]
    exact congrFun mem z
  obtain ⟨t,l,E,hB,pt⟩ := SlotsInit.scan C P (Nat.zero_add _) size
  refine ⟨t,34+l,.seq (block_exec _ _) E,by unfold Seed.cols;omega,pt.frame,⟨le_rfl,?_⟩,?_,?_⟩
  · unfold SlotsInit.inv Seed.cols at *
    omega
  · intro x
    rw [SlotsInit.val]
    exact (pt.past _ (Labels.slot_lt x)).1
  · intro x
    rw [SlotsInit.val]
    exact (pt.past _ (Labels.slot_lt x)).2

end
end WMI.Cost.WideOuter.Reduced


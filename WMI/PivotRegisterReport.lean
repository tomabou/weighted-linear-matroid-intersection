import WMI.PivotRegisterEngine

/-! The terminal command reads the physical, updated slot tables without
requiring a unit permutation for either numerical matrix or a full-width
packed mirror. Only the flag block and the left/right label tapes change. -/

namespace WMI.PivotCache.Rebase.Export.Physical
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.PivotCache WMI.PivotCache.Rebase.Export
open WMI.Cost WMI.Cost.Trace WMI.GX WMI.GX.Net.Priority
variable {F : Type} [Field F] {q b r n d i : ℕ} {a : Problem F r n}
variable {m : Match a d i} {B : Twin.Book F r n} {s t : State b}

theorem flag_at (A : Maps B m) (V : ∀ x, Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels) (x : Fin n ⊕ Fin r)
    (fit : SlotsInit.stop r n < 2^b) :
    transform true r (s.mem (word b (source r n false true+Prepare.idx x))) =
      word b (flag m x).toNat := by
  have inv := (V false).inv (place B x)
  unfold place at inv
  rw [Equiv.apply_symm_apply] at inv
  change s.mem (word b (source r n false true+Prepare.idx x)) = word b (Labels.slot (place B x)) at inv
  have h₁ := Labels.slot_lt (place B x)
  have h₂ : r+(n+r)<2^b := by unfold SlotsInit.stop Seed.cols at fit;omega
  rw [inv,transform,ite_eq_left rfl,Bin.eval,word_exact (h₁.trans h₂),word_exact (by omega)]
  classical
  by_cases h : ∃ j, m.b j=x
  · simp [A.mem x,flag,h]
  · simp [A.mem x,flag,h]

theorem basis_at (A : Maps B m) (V : ∀ x, Labels.Image s (SlotsInit.index x r n) (SlotsInit.inv x r n) (B.layout x).labels) (j : Fin r) (x : Bool) :
    transform false r (s.mem (word b (source r n x false+j.val))) =
      word b (Prepare.idx (m.b (if x then m.π j else j))) := by
  have eq := (V x).fwd (.inl j)
  change s.mem (word b (source r n x false+j.val)) = word b ((B.layout x).basic j).val at eq
  rw [eq]
  cases x
  · rw [A.lhs];rfl
  · rw [A.rhs];rfl

theorem report_keep {x c : Bool}
    (W : Written s t c r (source r n x c) (dest r n x c) (Rebase.Export.count r n c) (Rebase.Export.count r n c)) :
    ∀ z : Word b, protectedWord r n z.val → t.mem z=s.mem z := by
  intro z h
  apply W.frame z
  simp only [protectedWord,dest,Rebase.Export.count,First.layout,Slots.base] at h ⊢
  split_ifs <;> omega

theorem report (h₀ : s.mem (word b 0)=word b r) (h₁ : Bank.Header s n)
    (V : ∀ side, Labels.Image s (SlotsInit.index side r n)
        (SlotsInit.inv side r n) (B.layout side).labels)
    (A : Maps B m) (fit : SlotsInit.stop r n<2^b) :
    ∃ t, Exec program s (ticks r n) t ∧ Result t m ∧
      (∀ z : Word b, protectedWord r n z.val → t.mem z=s.mem z) ∧
      (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨v,hv,V₀⟩ := sweep (s:=s) ⟨h₀,h₁⟩ false true fit
  have fr := report_keep V₀
  have lo : 1<(First.layout r n).flag := by
    simp only [First.layout,Cold.scratch,Cold.right,Cold.left];omega
  have hi : Slots.base r n+10*r<2^b := by
    unfold SlotsInit.stop Seed.limit Seed.second Seed.first at fit
    omega
  have qlo : (First.layout r n).flag≤Slots.base r n+10*r := by
    simp [First.layout,Slots.base];omega
  have F (p : ℕ) (hp : p≤1) : (word b p).val<(First.layout r n).flag :=
    (Nat.mod_le _ _).trans_lt (hp.trans_lt lo)
  have box {u v : State b} (M : ∀ z : Word b, protectedWord r n z.val → v.mem z=u.mem z)
      (J : ∀ x, Labels.Image u (SlotsInit.index x r n)
        (SlotsInit.inv x r n) (B.layout x).labels) :
      (∀ x, Labels.Image v (SlotsInit.index x r n)
        (SlotsInit.inv x r n) (B.layout x).labels) := by
    intro x
    have L : Slots.base r n+10*r≤SlotsInit.index x r n := by
      have base := (SlotsInit.bounds x r n).1
      unfold Seed.limit Seed.second Seed.first at base
      omega
    exact Twin.tag_frame (J x) (fun z hz _=>M _ (.inr (.inr (L.trans hz))))
  obtain ⟨w,hw,W⟩ := sweep (s:=v) ⟨(fr _ (.inl (F _ (by decide)))).trans h₀,
    (fr _ (.inl (F _ (by decide)))).trans h₁⟩ false false fit
  have fw := report_keep W
  obtain ⟨t,ht,T⟩ := sweep (s:=w)
    ⟨(fw _ (.inl (F _ (by decide)))).trans ((fr _ (.inl (F _ (by decide)))).trans h₀),
    (fw _ (.inl (F _ (by decide)))).trans ((fr _ (.inl (F _ (by decide)))).trans h₁)⟩ true false fit
  have ft := report_keep T
  have hd : n+r<2^b := by unfold SlotsInit.stop Seed.cols at fit;omega
  refine ⟨t,?_,⟨?_,?_,?_⟩,fun z hz => (ft z hz).trans ((fw z hz).trans (fr z hz)),?_,?_,?_⟩
  · rw [show ticks r n = 59+(8*(n+r)+1)+(59+(8*r+1)+(59+(8*r+1))) by unfold ticks;omega]
    exact .seq hv (.seq hw ht)
  · intro j
    have hj := Cost.Link.label_lt j
    have lo : (First.layout r n).flag+Cost.Prepare.idx j < Slots.base r n := by
      simp only [First.layout,Slots.base];omega
    have addr := word_exact (b:=b) (lo.trans (lt_of_le_of_lt (Nat.le_add_right _ _) hi))
    rw [T.frame _ (Or.inl (by rw [addr];change _ < Slots.base r n+8*r+r;omega)),
      W.frame _ (Or.inl (by rw [addr];change _ < Slots.base r n+8*r;omega))]
    exact (V₀.past _ hj).trans (flag_at A V j fit)
  · intro j
    have lo : Transfer.lpos r n j.val < Slots.base r n+8*r+r := Nat.add_lt_add_left j.isLt _
    have addr := word_exact (b:=b) (lo.trans (show Slots.base r n+8*r+r < 2^b by omega))
    unfold Transfer.pl
    rw [T.frame _ (Or.inl (by rw [addr];exact lo))]
    have eq : w.mem (word b (Transfer.lpos r n j.val)) = word b (Cost.Prepare.idx (m.b j)) :=
      (W.past _ j.isLt).trans (basis_at A (box fr V) j false)
    rw [eq,word_exact ((Cost.Link.label_lt _).trans hd)]
  · intro j
    have eq : t.mem (word b (Transfer.rpos r n j.val)) = word b (Cost.Prepare.idx (m.b (m.π j))) :=
      (T.past _ j.isLt).trans (basis_at A (box fw (box fr V)) j true)
    rw [Transfer.pr,eq,word_exact ((Cost.Link.label_lt _).trans hd)]
  · rw [Rows.saved ht 190 rfl,Rows.saved hw 190 rfl,Rows.saved hv 190 rfl]
  · rw [Rows.saved ht 191 rfl,Rows.saved hw 191 rfl,Rows.saved hv 191 rfl]
  · rw [Rows.saved ht 192 rfl,Rows.saved hw 192 rfl,Rows.saved hv 192 rfl]

end WMI.PivotCache.Rebase.Export.Physical

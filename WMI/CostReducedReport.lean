import WMI.CostReducedCarry
import WMI.PivotRebaseMatchOut

/-! Actual compact report flags and the two basis tapes. The matched
flag comes from the real inverse slot tape, not a recheck of independence. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Packed WMI.PivotCache WMI.PivotCache.Rebase.Export
open WMI.Cost.Wide WMI.GX WMI.GX.Net.Priority
noncomputable section
variable {F : Type} [Field F] {q b r n d i : ℕ} {a : Problem F r n}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d i} {B : Twin.Book F r keep.card} {s t : State b}

structure MatchMaps (B : Twin.Book F r keep.card) (m : Current a keep d i)
    (lab : Fin keep.card ≃ Kept keep) : Prop where
  left : ∀ j, (B.layout false).basic j=seedEquiv lab (.inl (m.b j))
  right : ∀ j, (B.layout true).basic j=seedEquiv lab (.inl (m.b (m.π j)))

theorem matched_maps {i : ℕ} {prev : Current a keep d (i+1)} {out : WMI.Cost.Wide.Semantic.Phase prev}
    (full : out.state.deficit=0) (A : Twin.Aligned (seedEquiv lab) (columnEquiv lab) (columnEquiv lab) B out) :
    MatchMaps B (close prev out full) lab := by
  obtain ⟨_,_,L,R,_,_⟩ := close_data full
  constructor
  · intro j
    rw [A.left.basic,out.q.grid.left,Boundary.left_extract full,L]
  · intro j
    rw [A.right.basic,out.q.grid.right,Boundary.right_extract full,L,R]
    rfl

def matchedFlag (m : Current a keep d i) (x : Kept keep ⊕ Fin r) : Bool := by
  classical
  exact decide (∃ j, m.b j=x)

def slotPlace (B : Twin.Book F r keep.card) (lab : Fin keep.card ≃ Kept keep) (x : Kept keep ⊕ Fin r) :=
  (B.layout false).labels.symm (seedEquiv lab (.inl x))

theorem MatchMaps.mem (A : MatchMaps B m lab) (x : Kept keep ⊕ Fin r) :
    Labels.slot (slotPlace B lab x)<r ↔ ∃ j, m.b j=x := by
  constructor
  · intro h
    have eq : (B.layout false).labels (slotPlace B lab x) = seedEquiv lab (.inl x) :=
      Equiv.apply_symm_apply _ _
    generalize slotPlace B lab x=z at eq h
    cases z with
    | inl j =>
      change (B.layout false).basic j = _ at eq
      rw [A.left] at eq
      exact ⟨j,Sum.inl.inj ((seedEquiv lab).injective eq)⟩
    | inr j => change r+j.val<r at h;omega
  · rintro ⟨j,rfl⟩
    unfold slotPlace
    rw [← A.left,GX.Layout.basic,Equiv.symm_apply_apply]
    exact j.isLt

theorem MatchMaps.flag (A : MatchMaps B m lab)
    (V : Labels.Image s (SlotsInit.index false r keep.card) (SlotsInit.inv false r keep.card) (B.layout false).labels)
    (x : Kept keep ⊕ Fin r) (fit : SlotsInit.stop r keep.card<2^b) :
    transform true r (s.mem (word b (source r keep.card false true+number lab x))) =
      word b (matchedFlag m x).toNat := by
  have inv := V.inv (slotPlace B lab x)
  unfold slotPlace at inv
  rw [Equiv.apply_symm_apply] at inv
  change s.mem (word b (source r keep.card false true+number lab x)) =
    word b (Labels.slot (slotPlace B lab x)) at inv
  have h := Labels.slot_lt (slotPlace B lab x)
  have h₂ : r+(keep.card+r)<2^b := by unfold SlotsInit.stop Seed.cols at fit;omega
  rw [inv,transform,ite_eq_left rfl,Bin.eval,word_exact (h.trans h₂),word_exact (by omega)]
  classical
  by_cases h : ∃ j, m.b j=x
  · simp [A.mem x,matchedFlag,h]
  · simp [A.mem x,matchedFlag,h]

theorem MatchMaps.basis (A : MatchMaps B m lab)
    (V : ∀ x, Labels.Image s (SlotsInit.index x r keep.card) (SlotsInit.inv x r keep.card) (B.layout x).labels)
    (j : Fin r) (x : Bool) :
    transform false r (s.mem (word b (source r keep.card x false+j.val))) =
      word b (number lab (m.b (if x then m.π j else j))) := by
  have eq := (V x).fwd (.inl j)
  change s.mem (word b (source r keep.card x false+j.val)) = word b ((B.layout x).basic j).val at eq
  rw [eq]
  cases x
  · rw [A.left];rfl
  · rw [A.right];rfl

structure Reported (s : State b) (m : Current a keep d i) (lab : Fin keep.card ≃ Kept keep) : Prop where
  flag : ∀ j, s.mem (word b ((First.layout r keep.card).flag+number lab j))=word b (matchedFlag m j).toNat
  left : ∀ j : Fin r, Transfer.pl s r keep.card j.val=number lab (m.b j)
  right : ∀ j : Fin r, Transfer.pr s r keep.card j.val=number lab (m.b (m.π j))

theorem report_keep {x c : Bool}
    (W : Written s t c r (source r keep.card x c) (dest r keep.card x c) (Rebase.Export.count r keep.card c) (Rebase.Export.count r keep.card c)) :
    ∀ z : Word b, protectedWord r keep.card z.val → t.mem z=s.mem z := by
  intro z h
  apply W.frame z
  simp only [protectedWord,dest,Rebase.Export.count,First.layout,Slots.base] at h ⊢
  split_ifs <;> omega

theorem compact_report (h₀ : s.mem (word b 0)=word b r) (h₁ : Bank.Header s keep.card)
    (V : ∀ side, Labels.Image s (SlotsInit.index side r keep.card)
        (SlotsInit.inv side r keep.card) (B.layout side).labels)
    (A : MatchMaps B m lab) (fit : SlotsInit.stop r keep.card<2^b) :
    ∃ t, Exec program s (ticks r keep.card) t ∧ Reported t m lab ∧
      (∀ z : Word b, protectedWord r keep.card z.val → t.mem z=s.mem z) ∧
      (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨v,hv,V₀⟩ := sweep (s:=s) ⟨h₀,h₁⟩ false true fit
  have fr := report_keep V₀
  have lo : 1<(First.layout r keep.card).flag := by
    simp only [First.layout,Cold.scratch,Cold.right,Cold.left];omega
  have hi : Slots.base r keep.card+10*r<2^b := by
    unfold SlotsInit.stop Seed.limit Seed.second Seed.first at fit
    omega
  have qlo : (First.layout r keep.card).flag≤Slots.base r keep.card+10*r := by
    simp [First.layout,Slots.base];omega
  have F (p : ℕ) (hp : p≤1) : (word b p).val<(First.layout r keep.card).flag :=
    (Nat.mod_le _ _).trans_lt (hp.trans_lt lo)
  have box {u v : State b} (M : ∀ z : Word b, protectedWord r keep.card z.val → v.mem z=u.mem z)
      (J : ∀ x, Labels.Image u (SlotsInit.index x r keep.card)
        (SlotsInit.inv x r keep.card) (B.layout x).labels) :
      (∀ x, Labels.Image v (SlotsInit.index x r keep.card)
        (SlotsInit.inv x r keep.card) (B.layout x).labels) := by
    intro x
    have L : Slots.base r keep.card+10*r≤SlotsInit.index x r keep.card := by
      have base := (SlotsInit.bounds x r keep.card).1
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
  have hd : keep.card+r<2^b := by unfold SlotsInit.stop Seed.cols at fit;omega
  refine ⟨t,?_,⟨?_,?_,?_⟩,fun z hz => (ft z hz).trans ((fw z hz).trans (fr z hz)),?_,?_,?_⟩
  · rw [show ticks r keep.card = 59+(8*(keep.card+r)+1)+(59+(8*r+1)+(59+(8*r+1))) by unfold ticks;omega]
    exact .seq hv (.seq hw ht)
  · intro j
    have hj := number_lt (lab:=lab) j
    have lo : (First.layout r keep.card).flag+number lab j < Slots.base r keep.card := by
      simp only [First.layout,Slots.base];omega
    have addr := word_exact (b:=b) (lo.trans (lt_of_le_of_lt (Nat.le_add_right _ _) hi))
    rw [T.frame _ (Or.inl (by rw [addr];change _ < Slots.base r keep.card+8*r+r;omega)),
      W.frame _ (Or.inl (by rw [addr];change _ < Slots.base r keep.card+8*r;omega))]
    exact (V₀.past _ hj).trans (A.flag (V false) j fit)
  · intro j
    have lo : Transfer.lpos r keep.card j.val < Slots.base r keep.card+8*r+r := Nat.add_lt_add_left j.isLt _
    have addr := word_exact (b:=b) (lo.trans (show Slots.base r keep.card+8*r+r < 2^b by omega))
    unfold Transfer.pl
    rw [T.frame _ (Or.inl (by rw [addr];exact lo))]
    have eq : w.mem (word b (Transfer.lpos r keep.card j.val)) = word b (number lab (m.b j)) :=
      (W.past _ j.isLt).trans (A.basis (box fr V) j false)
    rw [eq,word_exact ((number_lt _).trans hd)]
  · intro j
    have eq : t.mem (word b (Transfer.rpos r keep.card j.val)) = word b (number lab (m.b (m.π j))) :=
      (T.past _ j.isLt).trans (A.basis (box fw (box fr V)) j true)
    rw [Transfer.pr,eq,word_exact ((number_lt _).trans hd)]
  · rw [Rows.saved ht 190 rfl,Rows.saved hw 190 rfl,Rows.saved hv 190 rfl]
  · rw [Rows.saved ht 191 rfl,Rows.saved hw 191 rfl,Rows.saved hv 191 rfl]
  · rw [Rows.saved ht 192 rfl,Rows.saved hw 192 rfl,Rows.saved hv 192 rfl]

end
end WMI.Cost.WideOuter.Reduced

import WMI.CostReducedBankScalar
import WMI.GXPlateInput

/-! Physical signed keys for the actual compact stage, with one shared
numbering of the prior objectives, free labels and fresh singletons. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical WMI.Search
open WMI.GX.Net.Physical.Book.Link
noncomputable section

variable {F : Type} [Field F] {q b r n d i cut : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d (i+1)}
variable {D₀ D₁ : Matrix (Fin r) (Kept keep ⊕ Fin r) F} {c : GX.Scale D₀ D₁}

def compactLabels (lab : Fin keep.card ≃ Kept keep) := List.ofFn ((columnEquiv (r:=r) lab).symm)

omit [Field F] in
theorem compact_nodup : (compactLabels (r:=r) lab).Nodup :=
  List.nodup_ofFn.mpr (columnEquiv lab).symm.injective

omit [Field F] in
theorem compact_pos {j : ℕ} {z : Kept keep ⊕ Fin r} (h : (compactLabels lab)[j]?=some z) :
    (columnEquiv lab z).val=j := by
  unfold compactLabels at h
  have lt : j < (List.ofFn ((columnEquiv (r:=r) lab).symm)).length := by
    by_contra! he
    rw [List.getElem?_eq_none he] at h
    contradiction
  rw [List.getElem?_eq_getElem lt,List.getElem_ofFn,Option.some.injEq] at h
  rw [←h,Equiv.apply_symm_apply]

def compactBoot (c : GX.Scale D₀ D₁) (lab : Fin keep.card ≃ Kept keep) (cut : ℕ) :=
  WMI.GX.Net.Priority.boot c (labels:=compactLabels lab) compact_label_mem cut

theorem compact_align : Edit.Aligned (compactBoot c lab cut).p (compactBoot c lab cut).q.labels :=
  Edit.aligned_first r compact_label_mem compact_nodup

theorem compact_tag (z : (Kept keep ⊕ Fin r) ⊕ Fin r) : (compactBoot c lab cut).p.tag z=slot lab z := by
  cases z with
  | inl z =>
    let j := columnEquiv lab z
    have hj : j.val<(compactLabels (r:=r) lab).length := by simp [compactLabels]
    have H : (compactLabels (r:=r) lab)[j.val]?=some z := by
      unfold compactLabels
      rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
      exact congrArg some ((columnEquiv lab).symm_apply_apply z)
    have got := (compact_align (c:=c) (lab:=lab) (cut:=cut)) j.val (.inl z)
    exact got (by
      change ((compactLabels lab).map Sum.inl ++ (List.finRange r).map Sum.inr)[j.val]?=_
      rw [List.getElem?_append_left (by simpa only [List.length_map] using hj),List.getElem?_map,H]
      rfl)
  | inr j =>
    change (compactLabels lab).length+j.val=keep.card+r+j.val
    simp [compactLabels]

theorem compact_keys (K : ∀ j, Adjust.At s ((First.layout r keep.card).key+8*slot lab j)
      ⟨⟨GX.doubled c.u c.q j,1,false⟩,0⟩ ∧
    Adjust.At s ((First.layout r keep.card).key+8*slot lab j+4)
      ⟨⟨-GX.doubled c.v (c.q ∘ c.π) j,0,false⟩,0⟩) :
    Edit.Initial (compactBoot c lab cut) s (First.layout r keep.card).key (fun _=>false) := by
  let u := compactBoot c lab cut
  intro j w h
  rw [List.getElem?_map] at h
  cases eq : (ordered u.p u.q.labels)[j]? with
  | none => rw [eq] at h;contradiction
  | some z =>
    rw [eq,Option.map_some,Option.some.injEq] at h
    subst w
    have J := (compact_align (c:=c) (cut:=cut) (lab:=lab)).loc eq
    rcases z with ⟨side,z⟩
    change Edit.recordId side (u.p.tag z)=j at J
    have tag : u.p.tag z=slot lab z := compact_tag z
    rw [←J,tag]
    cases side
    · rw [show (First.layout r keep.card).key+4*Edit.recordId false (slot lab z)=
        (First.layout r keep.card).key+8*slot lab z by simp [Edit.recordId];omega]
      exact ⟨(K z).1.price,(K z).1.priority,(K z).1.edited⟩
    · rw [show (First.layout r keep.card).key+4*Edit.recordId true (slot lab z)=
        (First.layout r keep.card).key+8*slot lab z+4 by simp [Edit.recordId];omega]
      exact ⟨(K z).2.price,(K z).2.priority,(K z).2.edited⟩

theorem compact_keys_after_nil {u : Stage c (Kept keep ⊕ Fin r) (Kept keep ⊕ Fin r)} {p : ℕ}
    {f : V (Kept keep ⊕ Fin r) r → Bool} (H : Edit.Initial u s p f) :
    Edit.After u s p [] f := by
  have priority : u.p.editedPriority u.q.top []=u.p := by
    have aux (x : Priority (Kept keep ⊕ Fin r) r) (h : ℕ) : x.editedPriority h []=x := by
      cases x
      simp [editedPriority]
    exact aux u.p u.q.top
  have left : u.p.editedLeft u.state [] u.x=u.x := by
    funext z;cases z <;> simp [editedLeft]
  have right : u.p.editedRight u.state [] u.y=u.y := by
    funext z;cases z <;> simp [editedRight]
  rw [Edit.After,priority,left,right]
  exact H

theorem first_weights (ha : a.admissible d)
    (H : FirstImage s e a d lab (firstScale a d keep ha)) (j : Kept keep ⊕ Fin r) :
    s.mem (word b ((First.layout r keep.card).wt+(compactBoot (firstScale a d keep ha) lab cut).p.tag (.inl j))) =
      Signed.enc b ((firstScale a d keep ha).w j) := by
  rw [compact_tag]
  change s.mem (word b ((First.layout r keep.card).wt+number lab j))=_
  rw [←(H.weights j).2.1,Edit.enc_dec]

theorem next_weights (H : Fresh s t e lab m) (j : Kept keep ⊕ Fin r) :
    t.mem (word b ((First.layout r keep.card).wt+(compactBoot (Wide.next m) lab cut).p.tag (.inl j))) =
      Signed.enc b ((Wide.next m).w j) := by
  rw [compact_tag]
  change t.mem (word b ((First.layout r keep.card).wt+number lab j))=_
  rw [←(H.weights j).2.1,Edit.enc_dec]

theorem first_keys (ha : a.admissible d)
    (H : FirstImage s e a d lab (firstScale a d keep ha)) :
    Edit.Initial (compactBoot (firstScale a d keep ha) lab cut) s
      (First.layout r keep.card).key (fun _=>false) :=
  compact_keys H.keys

theorem next_keys (H : Fresh s t e lab m) :
    Edit.Initial (compactBoot (Wide.next m) lab cut) t (First.layout r keep.card).key (fun _=>false) :=
  compact_keys H.keys

end
end WMI.Cost.WideOuter.Reduced

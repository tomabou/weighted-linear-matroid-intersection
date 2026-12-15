import WMI.CostReducedBankKeys
import WMI.GXAtlasStage

/-! The packed-restart atlas consumes the genuine compact slot arrays;
the full-input rank condition is not assumed on the retained columns. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical
open WMI.GX.Net.Physical.Book.Link WMI.GX.Net.Physical.Book.Link.Build
noncomputable section

variable {F : Type} [Field F] {q b r n k d i cut p D : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d (i+1)}
variable {D₀ D₁ : Matrix (Fin r) (Kept keep ⊕ Fin r) F} {c : GX.Scale D₀ D₁}
variable {u : Stage c (Kept keep ⊕ Fin r) (Kept keep ⊕ Fin r)}

def CompactMaps (s : State b) (r k : ℕ) := ∀ side,
  Labels.Image s (SlotsInit.index side r k) (SlotsInit.inv side r k) (SlotsInit.order r (k+r))

def compactMapsCode : Cmd := .seq (SlotsInit.init false) (SlotsInit.init true)

omit [Field F] in
theorem compact_maps (h₀ : s.mem (word b 0)=word b r) (h₁ : s.mem (word b 1)=word b k)
    (fits : SlotsInit.stop r k<2^b) :
    ∃ t n, Exec compactMapsCode s n t ∧ n≤71+24*Seed.cols r k ∧ CompactMaps t r k ∧
      Load.Outside s t (Seed.limit r k) (4*Seed.cols r k) := by
  obtain ⟨v,J,A,hJ,fv,left⟩ := compact_map false h₀ h₁ fits
  have pos : 1<Seed.limit r k := by unfold Seed.limit Seed.second Seed.first Slots.base scratch Cold.right Cold.left;omega
  have N : 1<2^b := by unfold SlotsInit.stop at fits;omega
  have P : SlotsInit.index false r k=Seed.limit r k := by simp [SlotsInit.index]
  have hd₀ : v.mem (word b 0)=word b r := by
    apply (fv _ (.inl (by rw [word_exact (by omega),P];exact Nat.zero_lt_of_lt pos))).trans h₀
  have hd₁ : v.mem (word b 1)=word b k := by
    apply (fv _ (.inl (by rw [word_exact N,P];exact pos))).trans h₁
  obtain ⟨t,L,B,hL,ft,right⟩ := compact_map true hd₀ hd₁ fits
  refine ⟨t,J+L,.seq A B,by omega,?_,?_⟩
  · intro side
    cases side
    · exact SlotsInit.keep left ft
    · exact right
  · intro z hz
    rw [ft z (by unfold SlotsInit.index;cases hz <;> simp at * <;> omega),
      fv z (by unfold SlotsInit.index;cases hz <;> simp at * <;> omega)]

variable [DecidableEq F]
omit [DecidableEq F] in
theorem compactAtlas (M : CompactMaps s r keep.card) (fit : Seed.cols r keep.card<2^b)
    (nd : (compactBoot c lab cut).q.labels.Nodup)
    (space : Space (compactBoot c lab cut).q.labels.length r b) :
    Atlas.Present s (Atlas.tags ((compactBoot c lab cut).book nd space) (compactBoot c lab cut).p) r
      (Atlas.sources r keep.card) := by
  let u := compactBoot c lab cut
  let book := u.book nd space
  rintro ⟨side,free⟩ j x hx
  cases free
  · change (((List.finRange r).map (fun i => (side,(book.side side).basic i))).map
      (fun v => u.p.tag v.2))[j]? = some x at hx
    rw [List.getElem?_map,List.getElem?_map] at hx
    have hj : j<(List.finRange r).length := by
      by_contra! h
      rw [List.getElem?_eq_none h] at hx
      contradiction
    rw [List.getElem?_eq_getElem hj,List.getElem_finRange,Option.map_some,
      Option.map_some,Option.some.injEq] at hx
    subst x
    let z : Fin r := ⟨j,by simpa using hj⟩
    have T : (book.side side).basic z = Sum.inr z := by cases side <;> rfl
    change u.p.tag ((book.side side).basic z)<2^b ∧
      s.mem (word b (SlotsInit.index side r keep.card+j))=word b (u.p.tag ((book.side side).basic z))
    rw [T,compact_tag]
    have K := (M side).fwd (Sum.inl z)
    rw [SlotsInit.val] at K
    change s.mem (word b (SlotsInit.index side r keep.card+j))=
      word b (SlotsInit.number r (keep.card+r) j) at K
    rw [SlotsInit.number,ite_eq_left z.isLt] at K
    exact ⟨by have := slot_lt (lab:=lab) (.inr z);unfold Seed.cols at fit;omega,K⟩
  · change ((u.q.labels.map (fun t => (side,(book.side side).free t))).map
      (fun v => u.p.tag v.2))[j]? = some x at hx
    rw [List.getElem?_map,List.getElem?_map] at hx
    change Option.map _ (Option.map _ ((compactLabels lab)[j]?))=some x at hx
    cases E : (compactLabels lab)[j]? with
    | none => rw [E] at hx;contradiction
    | some z =>
      rw [E,Option.map_some,Option.map_some,Option.some.injEq] at hx
      subst x
      have T : (book.side side).free z=Sum.inl z := by cases side <;> rfl
      change u.p.tag ((book.side side).free z)<2^b ∧
        s.mem (word b (SlotsInit.index side r keep.card+r+j))=word b (u.p.tag ((book.side side).free z))
      rw [T,compact_tag]
      have J := compact_pos E
      have K := (M side).fwd (Sum.inr (columnEquiv lab z))
      rw [SlotsInit.val] at K
      change s.mem (word b (SlotsInit.index side r keep.card+(r+(columnEquiv lab z).val)))=
        word b (SlotsInit.number r (keep.card+r) (r+(columnEquiv lab z).val)) at K
      rw [J,←Nat.add_assoc,SlotsInit.number,ite_eq_right (by omega : ¬r+j<r),
        Nat.add_sub_cancel_left] at K
      have N : slot lab (Sum.inl z)=j := J
      rw [N]
      exact ⟨by have := (columnEquiv lab z).isLt;unfold Seed.cols at fit;omega,K⟩

omit [DecidableEq F] in
theorem compactPlate (M : CompactMaps s r keep.card) (hr : 0<r)
    (lo : SlotsInit.stop r keep.card≤D) (hi : D<2^b)
    (K : Edit.Initial (compactBoot c lab cut) s (First.layout r keep.card).key (fun _=>false))
    (H : ∀ side z, Build.Clean b r (Plate.costAt (compactBoot c lab cut) [] side z)) :
    Plate.Base (compactBoot c lab cut) s (First.layout r keep.card).key D []
      (fun _=>false) (Atlas.sources r keep.card) := by
  have N : (compactBoot c lab cut).q.labels.length=keep.card+r := by
    change (compactLabels (r:=r) lab).length=_
    simp [compactLabels]
  have fit : Seed.cols r keep.card<2^b := by unfold SlotsInit.stop at lo;omega
  refine ⟨hr,compact_align,compact_keys_after_nil K,?_,hi,H,?_,compactAtlas M fit⟩
  · rw [N]
    simp only [First.layout,Slots.base,SlotsInit.stop,Seed.limit,Seed.second,Seed.first,Seed.cols] at lo ⊢
    omega
  · intro side
    rw [N]
    simp only [Atlas.sources,SlotsInit.index,SlotsInit.stop,Seed.cols] at lo ⊢
    cases side <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

end
end WMI.Cost.WideOuter.Reduced

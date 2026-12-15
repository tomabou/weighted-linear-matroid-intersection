import WMI.CostReducedBankAtlas

/-! Price and slot specialization of the shared packed-plate ABI.
The numerical bound uses the original input length, not the retained
ground. This bridge does not assume compact full row rank. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical WMI.Search
open WMI.GX.Net.Physical.Book.Link WMI.GX.Net.Physical.Book.Link.Build
open WMI.Cost.PriceWidth
noncomputable section

variable {F : Type} [Field F] {q b r n d i cut D ℓ : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d (i+1)}
variable {D₀ D₁ : Matrix (Fin r) (Kept keep ⊕ Fin r) F} {c : GX.Scale D₀ D₁}
variable {u : Stage c (Kept keep ⊕ Fin r) (Kept keep ⊕ Fin r)} {es : List Event}
variable {f : V (Kept keep ⊕ Fin r) r → Bool}

theorem compact_clean (B : Rebase.Range r n d b) (L : ℓ+1≤lengthBits r n d)
    (H : u.Small (envelope r (ℓ+1)+1)) :
    ∀ side z, Build.Clean b r (Plate.costAt u es side z) := by
  intro side z
  have bound := B.price L
  have rdx := (Lane.radix_size r).2
  have hx := (Stage.editedLeft_le (p:=u.p) (es:=es) (s:=u.state) u.x z).trans
    (Nat.add_le_add_right (H z).1 1)
  have hy := (Stage.editedRight_le (p:=u.p) (es:=es) (s:=u.state) u.y z).trans
    (Nat.add_le_add_right (H z).2 1)
  rw [←envelope_step] at bound hx hy
  cases side <;> simp only [Build.Clean,Plate.costAt,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem compact_bootSmall (H : ∀ j, (c.u j).natAbs ≤ envelope r ℓ ∧ (c.v j).natAbs ≤ envelope r ℓ) :
    (compactBoot c lab cut).Small (envelope r (ℓ+1)+1) := by
  have G (j) : (2*c.u j+1).natAbs ≤ 2*envelope r ℓ+1 := by
    refine (Int.natAbs_add_le _ 1).trans ?_
    rw [Int.natAbs_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (H j).1) _
  have J (j) : (2*c.v j+1).natAbs ≤ 2*envelope r ℓ+1 := by
    refine (Int.natAbs_add_le _ 1).trans ?_
    rw [Int.natAbs_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (H j).2) _
  have L : 2*envelope r ℓ+1≤envelope r (ℓ+1)+1 := by rw [←envelope_step];omega
  intro z
  cases z with
  | inl j =>
    change (2*c.u j+1).natAbs≤_ ∧ (2*c.v j+1).natAbs≤_
    exact ⟨(G j).trans L,(J j).trans L⟩
  | inr j =>
    change (2*c.u (c.q j)+1).natAbs≤_ ∧ (2*c.v (c.q (c.π j))+1).natAbs≤_
    exact ⟨(G _).trans L,(J _).trans L⟩

theorem compact_key_lease (lo : SlotsInit.stop r keep.card ≤ D) :
    (First.layout r keep.card).key+8*(keep.card+r+r)≤D := by
  simp only [First.layout,Slots.base,SlotsInit.stop,Seed.limit,Seed.second,Seed.first,Seed.cols] at lo ⊢
  omega

theorem later_plate (labels : u.q.labels=compactLabels lab)
    (hr : 0<r) (lo : SlotsInit.stop r keep.card≤D) (hi : D<2^b)
    (K : Edit.Aligned u.p u.q.labels)
    (E : Edit.After u s (First.layout r keep.card).key es f)
    (H : ∀ side z, Build.Clean b r (Plate.costAt u es side z))
    (tags : ∀ nd (space : Space u.q.labels.length r b), Atlas.Present s (Atlas.tags (u.book nd space) u.p) r
      (Atlas.sources r keep.card)) :
    Plate.Base u s (First.layout r keep.card).key D es f (Atlas.sources r keep.card) := by
  have N : u.q.labels.length=keep.card+r := by rw [labels];simp [compactLabels]
  refine ⟨hr,K,E,by rw [N];exact compact_key_lease lo,hi,H,?_,tags⟩
  intro side
  rw [N]
  simp only [Atlas.sources,SlotsInit.index,SlotsInit.stop,Seed.cols] at lo ⊢
  cases side <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem first_plate (ha : a.admissible d) (M : CompactMaps s r keep.card) (H : FirstImage s e a d lab (firstScale a d keep ha))
    (lo : SlotsInit.stop r keep.card≤D) (hi : D<2^b) (B : Rebase.Range r n d b)
    (L : ℓ+1≤lengthBits r n d)
    (S : ∀ j, ((firstScale a d keep ha).u j).natAbs ≤ envelope r ℓ ∧
      ((firstScale a d keep ha).v j).natAbs ≤ envelope r ℓ) :
    Plate.Base (compactBoot (firstScale a d keep ha) lab cut) s (First.layout r keep.card).key D []
      (fun _=>false) (Atlas.sources r keep.card) :=
  compactPlate M ha.1 lo hi (first_keys ha H) (compact_clean B L (compact_bootSmall S))

theorem next_plate (hr : 0<r) (M : CompactMaps t r keep.card) (H : Fresh s t e lab m)
    (lo : SlotsInit.stop r keep.card≤D) (hi : D<2^b) (B : Rebase.Range r n d b)
    (L : ℓ+1≤lengthBits r n d) (S : WMI.Cost.Wide.Semantic.ReducedSmall m (envelope r ℓ)) :
    Plate.Base (compactBoot (Wide.next m) lab cut) t (First.layout r keep.card).key D []
      (fun _=>false) (Atlas.sources r keep.card) :=
  compactPlate M hr lo hi (next_keys H) (compact_clean B L (compact_bootSmall S))

end
end WMI.Cost.WideOuter.Reduced

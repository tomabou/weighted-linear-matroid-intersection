import WMI.StepColumnPairPlace

/-! Concrete disjointness between either recoder and all extant immutable
Step metadata, as well as the other numerical bank and its forward tape. -/
namespace WMI.PivotCache.TwinDual.Recode.Place
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side)
variable {F : Type} [Field F] {b q r n H g h A : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h}
  {π η' : Bool → Fin (cols r n) ≃ Fin (cols r n)}

private theorem low_partial {Z : Layout r n} {x : Bool} {z : ℕ}
    (hz : z<4*A)
    (map : Off (Z.data x).map ((Z.data x).map+cols r n) z)
    (bank : Off (ColumnBank.slab (side g h x) n q r (cols r n))
      (ColumnBank.slab (side g h x) n q r (cols r n)+ColumnCommit.words q H r (cols r n)) z) :
    OffSide Z x (slabs A x) q H g h z := by
  unfold OffSide
  refine ⟨map,?_,?_,bank,?_,?_,?_,?_⟩ <;> left <;> simp only [slabs] <;> omega

theorem geometry (R : Room P (PlaceFixed.layout P r n H π) H b)
    (E : Extents A q H r n) (endrooms : stop (PlaceFixed.layout P r n H π) q H≤A)
    (full : 10*A<2^b) :
    PairRoom (PlaceFixed.layout P r n H π) (slabs A) b q H g h A η' := by
  let Z := PlaceFixed.layout P r n H π
  let m := cols r n
  have hA := E.small
  have size := E.labels
  have bankLo (x : Bool) : start g h n x≤ColumnBank.slab (side g h x) n q r m :=
    (Nat.le_add_right _ _).trans ColumnBank.slab_low
  have bankHi (x : Bool) : ColumnBank.slab (side g h x) n q r m+ColumnCommit.words q H r m≤
      bankTop q r n H g h x :=
    ColumnBank.slab_hi.trans (Nat.le_add_right _ _)
  have baseTop (x : Bool) : bankTop q r n H g h x≤A :=
    (Nat.le_add_right _ _).trans ((R.bankStop x).trans endrooms)
  have hmap (x : Bool) : (Z.data x).map+m≤start g h n false := R.mapHi x
  have hmeta (x : Bool) : (Z.data x).headerAddr+25≤start g h n false := R.metaHi x
  have startTop (x : Bool) : start g h n x≤A :=
    (bankLo x).trans ((Nat.le_add_right _ _).trans ((bankHi x).trans (baseTop x)))
  have out0 (x : Bool) : ColumnBank.slab (side g h x) n q r m+ColumnCommit.words q H r m≤A :=
    (bankHi x).trans (baseTop x)
  have q0 : Z.keys+4≤start g h n false := R.keyhigh
  have n0 : SlotsInit.stop r n≤start g h n false := R.old.low false
  have far (x : Bool) {z : ℕ} (a0 : A≤z) (a1 : z<4*A) : OffSide Z x (slabs A x) q H g h z :=
    low_partial a1 (.inr ((hmap x).trans ((startTop false).trans a0))) (.inr ((out0 x).trans a0))
  have below (x : Bool) {z : ℕ} (hz : z<start g h n false)
      (off : Off (Z.data x).map ((Z.data x).map+m) z) :
      OffSide Z x (slabs A x) q H g h z :=
    low_partial (by have := startTop false;omega) off
      (.inl (hz.trans_le ((R.start_le x).trans (bankLo x))))
  refine ⟨fun x => side_room R E endrooms full x,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x z lo hi
    change A+16≤z at lo
    change z<A+16+16 at hi
    exact far x (by omega) (by omega)
  · change A+16+16≤2^b
    omega
  · intro z lo hi
    change 3*A≤z at lo
    change z<3*A+m at hi
    exact far false (by omega) (by omega)
  · intro x z lo hi
    have top := baseTop (!x)
    apply low_partial (by omega) (.inr ((hmap x).trans ((R.start_le _).trans lo)))
    have dis := R.primalApart (x:=x) (y:=(!x)) (by cases x <;> decide) lo
      (hi.trans_le (Nat.le_add_right _ _))
    exact dis.imp (fun h => h.trans_le (bankLo x)) (fun h => (bankHi x).trans ((Nat.le_add_right _ _).trans h))
  · intro x z lo hi
    have outer := hmap (!x)
    apply below x (hi.trans_le outer)
    change Off (PlaceFixed.lowMap r n x) (PlaceFixed.lowMap r n x+m) z
    change PlaceFixed.lowMap r n (!x)≤z at lo
    change z<PlaceFixed.lowMap r n (!x)+m at hi
    cases x
    · exact .inr (by simp only [PlaceFixed.lowMap,Bool.false_eq_true,ite_false,
        Bool.not_false,ite_true] at *;omega)
    · exact .inl (by simp only [PlaceFixed.lowMap,Bool.not_true,ite_true,
        Bool.false_eq_true,ite_false] at *;omega)
  · intro x z lo
    exact below x (lo.trans_le n0) (.inl (lo.trans_le (R.mapLow x)))
  · intro x z _ hi
    apply below x (hi.trans_le q0) (.inl (_))
    change z<PlaceFixed.lowMap r n x
    change z<PlaceFixed.lowKeys n+4 at hi
    unfold PlaceFixed.lowMap
    split <;> omega
  · intro x y z lo hi
    apply below x (hi.trans_le (hmeta y))
    change Off (PlaceFixed.lowMap r n x) (PlaceFixed.lowMap r n x+m) z
    change PlaceFixed.lowHeader r n y≤z at lo
    change z<PlaceFixed.lowHeader r n y+25 at hi
    cases x <;> cases y <;> unfold PlaceFixed.lowHeader PlaceFixed.lowMap at * <;> simp at *
    · exact .inr (by omega)
    · exact .inr (by omega)
    · exact .inl (by omega)
    · exact .inr (by omega)

theorem interval (x : Bool) (z : ℕ) (hi : z<A)
    (m : Off (PlaceFixed.lowMap r n x) (PlaceFixed.lowMap r n x+cols r n) z)
    (p : Off (ColumnBank.slab (side g h x) n q r (cols r n))
      (ColumnBank.slab (side g h x) n q r (cols r n)+ColumnCommit.words q H r (cols r n)) z) :
    OffSide (PlaceFixed.layout P r n H π) x (slabs A x) q H g h z := by
  exact low_partial (by omega) m p

end WMI.PivotCache.TwinDual.Recode.Place

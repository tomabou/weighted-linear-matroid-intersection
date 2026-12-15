import WMI.StepColumnPairJoin
import WMI.TwinDualPlace
import WMI.GXRankABI

/-! # Fixed simultaneous placement for the two Step template recoders
A single power A controls the layout. Each bank owns a separate forward
rank tape, so sorting the first does not destroy the second; the two
recoders then reuse the same six temporary slabs. All byte counts below
are counts of native words, not of scalar field symbols. -/
namespace WMI.PivotCache.TwinDual.Recode.Place
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side)
open WMI.GX.Net.Physical.Book.Link
variable {F : Type} [Field F] {b q r n H g h A : ℕ}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h}
  {π η' : Bool → Fin (cols r n) ≃ Fin (cols r n)}

def slabs (A : ℕ) (x : Bool) : Slabs :=
  ⟨(if x then 3 else 2)*A,4*A,8*A,6*A,7*A,9*A,5*A⟩

structure Extents (A q H r n : ℕ) : Prop where
  small : 32≤A
  packets : 2^H≤A
  labels : cols r n≤A
  rowPads : Planes.endSrc 0 q H r (cols r n)≤A
  columnPads : Planes.endSrc 0 q H (cols r n) r≤A

theorem Extents.radix {A q H r n : ℕ} (_E : Extents A q H r n)
    (large : 5*(cols r n)≤A) (pos : 0<r) (x : Bool) :
    Rank.last (slabs A x).fwd (cols r n)≤(slabs A x).fwd+A := by
  have h := WMI.Cost.Radix.base_le (n:=cols r n) (by unfold cols;omega)
  change (slabs A x).fwd+cols r n+cols r n+WMI.Cost.Radix.base (cols r n)+cols r n≤_
  omega

theorem extents (r n q H j : ℕ) (hr : 0<r) (hN : r≤n)
    (lanes : 2^H≤3*(n+2)) (expo : q+8≤j) :
    Extents ((n+2)^j) q H r n ∧ 5*cols r n≤(n+2)^j := by
  let B := n+2
  have hB : 3≤B := by unfold B;omega
  have hcols : cols r n≤3*B := by unfold cols B;omega
  have rB : r≤3*B := by unfold B;omega
  have coeff : 22*q+32≤B^(q+5) := calc
    _ ≤ 32*(q+1) := by omega
    _ ≤ 32*2^q := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    _ = 2^(q+5) := by rw [pow_add,mul_comm];rfl
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have size : (22*q+32)*B^2≤B^j := by
    calc
      _ ≤ B^(q+5)*B^2 := Nat.mul_le_mul_right _ coeff
      _ = B^(q+7) := by rw [←pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have bb : 1≤B^2 := Nat.pow_pos (by omega)
  have b₂ : B≤B^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left B (show 1≤B by omega)
  have bound (z y : ℕ) (hz : z≤3*B) (hy : y≤3*B) : Planes.endSrc 0 q H z y≤B^j := by
    have pad : Rows.parts z (2^H)*2^H≤z+2^H := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have pp : Rows.parts z (2^H)*2^H+1≤7*B := by omega
    have yy := Nat.mul_le_mul_right q ((Rows.parts_le (Nat.two_pow_pos H)).trans hy)
    have mul := Nat.mul_le_mul pp yy
    unfold Planes.endSrc Rect.endOf Planes.Z
    rw [Nat.zero_add]
    rw [show 7*B*(3*B*q)=21*(q*B^2) by ring] at mul
    have hq : q≤q*B^2 := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q bb
    have eq : (22*q+32)*B^2=22*(q*B^2)+32*B^2 := by ring
    rw [eq] at size
    omega
  have asz : 32≤B^j := by
    have s := Nat.mul_le_mul_right (B^2) (show 32≤22*q+32 by omega)
    have s' := Nat.mul_le_mul_left 32 bb
    omega
  have b18 := Nat.mul_le_mul_left 32 b₂
  have b32 := Nat.mul_le_mul_right (B^2) (show 32≤22*q+32 by omega)
  have Big : 32*B≤B^j := b18.trans (b32.trans size)
  change Extents (B^j) q H r n ∧ 5*cols r n≤B^j
  exact ⟨⟨asz,by omega,by omega,bound r (cols r n) rB hcols,bound (cols r n) r hcols rB⟩,by omega⟩

private theorem padded_end {p z y : ℕ} :
    Planes.endSrc p q H z y=p+Planes.endSrc 0 q H z y := by unfold Planes.endSrc Rect.endOf;omega

private theorem swapped_end {p z y : ℕ} :
    Planes.endDst p q H z y=p+Planes.endSrc 0 q H y z := by unfold Planes.endDst Planes.endSrc Rect.endOf;omega

private theorem compact_le {r n : ℕ} : ColumnCommit.words q H r n≤Planes.endSrc 0 q H r n := by
  have hr := Rect.cover r (2^H) (Nat.two_pow_pos H)
  have HH := Nat.mul_le_mul_right (Rows.parts n (2^H)*q) hr
  unfold ColumnCommit.words Rows.stride Planes.endSrc Rect.endOf Planes.Z
  rw [Nat.add_one_mul]
  omega

private theorem native_source (R : Room P (PlaceFixed.layout P r n H π) H b)
    (x : Bool) :
    Planes.endSrc (ColumnBank.slab (side g h x) n q r (cols r n)) q H r (cols r n)≤
      stop (PlaceFixed.layout P r n H π) q H := by
  let Z := PlaceFixed.layout P r n H π
  have G := R.planes x
  change Planes.Room b q (ReverseRefresh.src (side g h x) n q r (cols r n))
    (Z.data x).base (Z.data x).tile H r (cols r n) at G
  have p₀ : ColumnBank.slab (side g h x) n q r (cols r n) =
      ReverseRefresh.src (side g h x) n q r (cols r n) := rfl
  have fit : ColumnBank.slab (side g h x) n q r (cols r n) ≤
      bankTop q r n H g h x := (Nat.le_add_right _ _).trans
        (ColumnBank.slab_hi (G:=side g h x) (N:=n) (q:=q) (r:=r) (n:=cols r n) (H:=H))
        |>.trans (Nat.le_add_right _ _)
  have base : bankTop q r n H g h x≤(Z.data x).base :=
    (R.ts x).trans ((Nat.le_add_right _ _).trans ((R.pack x).trans ((Nat.le_add_right _ _).trans (R.ut x))))
  have qpos : 0<q := G.qPos
  have hi : Planes.endDst (Z.data x).base q H r (cols r n)≤stop Z q H :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (R.revStop x)
  rw [p₀]
  rcases G.banks with ok|bad
  · rw [swapped_end] at hi
    exact ok.trans ((Nat.le_add_right _ _).trans hi)
  · rw [swapped_end] at bad
    rw [p₀] at fit
    have c : q≤Planes.endSrc 0 q H (cols r n) r := Nat.le_add_left _ _
    omega

theorem side_room (R : Room P (PlaceFixed.layout P r n H π) H b)
    (E : Extents A q H r n) (endrooms : stop (PlaceFixed.layout P r n H π) q H≤A)
    (full : 10*A<2^b) (x : Bool) :
    SideRoom (PlaceFixed.layout P r n H π) x (slabs A x) b q H g h (η' x) := by
  let Z := PlaceFixed.layout P r n H π
  let G := ColumnBank.slab (side g h x) n q r (cols r n)
  let f := (slabs A x).fwd
  let n' := cols r n
  have qfit := R.qfit
  have lo : (Z.data x).map+n'≤Bank.ptr (side g h x) n := (R.mapHi x).trans (R.start_le x)
  have hA := E.small
  have hL := E.packets
  have hN := E.labels
  have qpos := (R.planes x).qPos
  have lpos := Nat.two_pow_pos H
  have base : Planes.endSrc G q H r n'≤A := (native_source R x).trans endrooms
  have bank : Bank.top (Bank.raw (side g h x) n) q r n' (2^H)≤A :=
    (Nat.le_add_right _ _).trans ((R.bankStop x).trans endrooms)
  have low : (Z.data x).map+n'≤A := lo.trans ((R.bankOrder x).trans ((R.bankStop x).trans endrooms))
  have fLo : 2*A≤f := by
    cases x
    · exact le_rfl
    · exact Nat.mul_le_mul_right A (by decide : 2≤3)
  have fHi : f≤3*A := by
    cases x
    · exact Nat.mul_le_mul_right A (by decide : 2≤3)
    · exact le_rfl
  have padR : Planes.endSrc 0 q H r n'≤A := E.rowPads
  have padC : Planes.endSrc 0 q H n' r≤A := E.columnPads
  have s0 : Planes.endDst (6*A) q H r n'≤7*A := by rw [swapped_end];omega
  have s1 : Planes.endSrc (7*A) q H n' r≤8*A := by rw [padded_end];omega
  have s2 : Planes.endDst (8*A) q H n' r≤9*A := by rw [swapped_end];omega
  have s3 : n'*(Rows.parts r (2^H)*q)≤A := compact_le.trans E.columnPads
  have rows : Rows.parts r (2^H)≤A := by have h := (Rows.parts_le (n:=r) lpos);unfold n' cols at *;omega
  have compact : ColumnCommit.words q H r n'≤A := compact_le.trans E.rowPads
  have compactFit : G+ColumnCommit.words q H r n'≤A := by
    have h := ColumnBank.slab_hi (G:=side g h x) (N:=n) (q:=q) (H:=H) (r:=r) (n:=n')
    exact h.trans ((Nat.le_add_right _ _).trans bank)
  let ρ := ColumnRelative.perm (Z.data x).perm (η' x)
  change ColumnRecode.Room b (Z.data x).map f (4*A) (8*A) (6*A) (7*A) (9*A) (5*A)
    q H r n' (side g h x) n (Z.data x).perm (η' x)
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,
    ⟨by omega,by omega,.inr (by omega),by omega⟩,?_,lo,by omega,by omega,
    ⟨by omega,by omega,by omega,by omega⟩⟩
  refine ⟨⟨?_,?_,?_,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,?_⟩
  · change Planes.Room b q G (6*A) (9*A) H r n'
    exact ⟨qpos,R.hB,by omega,by omega,by omega,(R.planes x).xyz,(R.planes x).xyy,
      .inl (by omega),.inl (by omega),.inl (by omega)⟩
  · refine ⟨qfit,by omega,by omega,by omega,by omega,by omega,?_⟩
    intro i hi j hj
    change 6*A+(PriorityRows.ids ρ i)*Rows.stride r q (2^H)+id j*q+q≤7*A
    have hI : (PriorityRows.ids ρ i)<n' := by
      rw [PriorityRows.ids,dite_eq_left hi]
      exact (ρ ⟨i,hi⟩).isLt
    have R₁ := Nat.mul_le_mul_right (Rows.parts r (2^H)*q) (Nat.succ_le_of_lt hI)
    have R₂ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at R₁ R₂
    unfold Rows.stride
    dsimp [id]
    omega
  · exact ⟨qpos,R.hB,by omega,by omega,by omega,(R.planes x).xyy,(R.planes x).xyz,
      .inl (by omega),.inl (by omega),.inl (by omega)⟩
  · change WMI.Cost.WideOuter.ReducedCopy.Room b (8*A) G 1 (ColumnCommit.words q H r n')
    refine ⟨fun i hi => ?_,by omega,by omega,by decide,fun i hi => .inr ?_⟩
    · rw [Nat.mul_one];omega
    · rw [Nat.mul_one];omega

end WMI.PivotCache.TwinDual.Recode.Place

import WMI.PivotReverseMirrorPlace
import WMI.PivotReverseMirrorRefresh
import WMI.PivotTwinVBank

/-! Leases, integer dimensions and literal lanes for the actual
guarded mirror. All source banks and immutable selectors lie below
the destination scratch, without free padding assumptions about data. -/
namespace WMI.PivotCache.ReverseMirror.Place
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.StepTranspose
open WMI.PivotCache.Seed
open WMI.PivotCache.Twin (Engines side Book)
open WMI.PivotCache.TwinDual
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
variable {F : Type} [Field F] {q r n H g h b : ℕ} {e : F ≃ Fin q} {η : ℝ}
  {P : Engines e η g h} {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {B : Book F r n} {s t : State b} {hb : 2^H≤b} {ρ : Equiv.Perm (Fin r)}

theorem reverse_before (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) :
    stop (VBank.Z P r n H perm) q H≤start P n := by
  apply (PlaceFixed.slab_after_reverse P R.old hL perm).trans
  unfold start PlaceFixed.slabBase
  omega

theorem bank_before (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) :
    Bank.top (Bank.raw h n) q r (cols r n) (2^H)≤start P n := by
  change bankTop q r n H g h true≤start P n
  exact (Nat.le_add_right _ _).trans ((R.bankStop true).trans (reverse_before R hL))

theorem rect (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) (fit : P.cell n≤2^b) :
    IndexCopy.RectRoom b q (ReverseRefresh.src h n q r (cols r n)) (map P n) (packets P r n)
      (Rows.stride (cols r n) q (2^H)) q (stage P n) r (Rows.parts (cols r n) (2^H)) (PriorityRows.ids ρ) id := by
  let L := (2:ℕ)^H
  let c := cols r n
  have h0 := (R.planes true)
  have Z := sizes (H:=H) R.old hL h0.qPos
  have h1 := (can_transpose R hL fit).fitSrc
  have h2 : r≤Rows.parts r L*L:=Rect.cover r L (Nat.two_pow_pos H)
  have h3 : r*Rows.stride c q L≤(Rows.parts r L*L+1)*(Rows.parts c L*q) :=
    Nat.mul_le_mul_right _ (h2.trans (Nat.le_succ _))
  have h4 : stage P n+r*Rows.stride c q L≤2^b := by
    change stage P n+(Rows.parts r L*L+1)*(Rows.parts c L*q)+q≤2^b at h1
    omega
  have h5 : Rows.parts c L<2^b :=
    (Rows.parts_le (Nat.two_pow_pos H)).trans_lt ((Nat.le_add_right _ _).trans_lt h0.xyy)
  have ids : 2*r+Rows.parts c L≤unit q n := Z.2.2.2.2
  have rp : map P n+r≤stage P n := by
    unfold map stage region
    omega
  have cp : packets P r n+Rows.parts c L≤stage P n := by
    unfold packets stage region
    omega
  refine ⟨R.qfit,(Nat.le_add_right _ _).trans_lt h0.xyz,h5,h4,rp,cp,?_⟩
  intro i hi j hj
  have iq : PriorityRows.ids ρ i<r := by
    simp only [PriorityRows.ids,dite_eq_left hi]
    exact (ρ ⟨i,hi⟩).isLt
  have qj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at qj
  have ri := Nat.mul_le_mul_right (Rows.stride c q L) (Nat.succ_le_of_lt iq)
  rw [Nat.succ_mul] at ri
  change j*q+q≤Rows.stride c q L at qj
  have bd : Bank.top (Bank.raw h n) q r c L≤start P n := bank_before R hL
  have rs : ReverseRefresh.src h n q r c+r*Rows.stride c q L≤Bank.top (Bank.raw h n) q r c L := by
    unfold Bank.top Start.offset Start.scratch ReverseRefresh.src
    rw [Nat.succ_mul]
    omega
  have bs : start P n≤stage P n := Nat.le_add_right _ _
  change ReverseRefresh.src h n q r c+PriorityRows.ids ρ i*Rows.stride c q L+j*q+q≤stage P n
  omega

theorem ordered (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) :
    map P n+r≤u P n ∧ u P n+(r+1)*Start.leftStride q r≤stage P n ∧
      stage P n+r*Rows.stride (cols r n) q (2^H)≤baseline P n ∧
      baseline P n+cols r n*Rows.stride r q (2^H)≤tile P n ∧ tile P n+2^H≤limit P n := by
  let L := (2:ℕ)^H
  let c := cols r n
  have Z := sizes (H:=H) R.old hL (R.planes false).qPos
  have rs : r*Rows.stride c q L≤unit q n := by
    have z := Z.2.1
    change 0+(Rows.parts r L*L+1)*(Rows.parts c L*q)+q≤unit q n at z
    have m := Nat.mul_le_mul_right (Rows.parts c L*q)
      ((Rect.cover r L (Nat.two_pow_pos H)).trans (Nat.le_succ _))
    change r*(Rows.parts c L*q)≤(Rows.parts r L*L+1)*(Rows.parts c L*q) at m
    change r*(Rows.parts c L*q)≤_
    exact m.trans (by omega)
  have ds : c*Rows.stride r q L≤unit q n := by
    have z := Z.2.2.1
    change 0+(Rows.parts c L*L+1)*(Rows.parts r L*q)+q≤unit q n at z
    have m := Nat.mul_le_mul_right (Rows.parts r L*q)
      ((Rect.cover c L (Nat.two_pow_pos H)).trans (Nat.le_succ _))
    change c*(Rows.parts r L*q)≤(Rows.parts c L*L+1)*(Rows.parts r L*q) at m
    change c*(Rows.parts r L*q)≤_
    exact m.trans (by omega)
  change r*Rows.stride c q L ≤ unit q n at rs
  change c*Rows.stride r q L ≤ unit q n at ds
  change map P n+r≤u P n ∧ u P n+(r+1)*Start.leftStride q r≤stage P n ∧
      stage P n+r*Rows.stride c q L≤baseline P n ∧
      baseline P n+c*Rows.stride r q L≤tile P n ∧ tile P n+L≤limit P n
  have maps := Z.2.2.2.2
  have a := Z.1
  have b := Z.2.2.2.1
  unfold map u stage baseline tile limit region
  omega

theorem end_aligned (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) :
    Planes.endDst (baseline P n) q H r (cols r n)≤tile P n := by
  have h := (sizes (H:=H) R.old hL (R.planes false).qPos).2.2.1
  change 0+(Rows.parts (cols r n) (2^H)*2^H+1)*(Rows.parts r (2^H)*q)+q≤unit q n at h
  unfold Planes.endDst Planes.Z Rect.endOf baseline tile region
  omega

end WMI.PivotCache.ReverseMirror.Place

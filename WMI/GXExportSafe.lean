import WMI.GXExportArea
import WMI.GXExportBank

/-! # Guard words, scratch and compact target placement -/
namespace WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

structure Safe (P : Engines e η g h) (Z : TwinDual.Layout r n) (b H : ℕ) : Prop where
  room : TwinDual.Room P Z H b
  place : stop Z q H ≤ P.cell n
  width : ptr (P.tier (q+25)) n < 2^b
  key : Z.keys = ptr 8 n

theorem Safe.width' (R : Safe P Z b H) : ptr (P.tier (q+16)) n < 2^b :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold Engines.tier;omega)) R.width

theorem Safe.roomy (R : Safe P Z b H) : high P r n b < 2^b :=
  (high_cap P R.room.old ((Nat.two_pow_pos H).trans_le R.room.hB)).trans R.width

theorem Safe.before (_R : Safe P Z b H) (side : Bool) :
    space P r n ≤ (plan P r n b).support side := by
  have lower : (plan P r n b).dictionary ≤ (plan P r n b).supportBase :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  exact (Nat.le_add_right _ _).trans (lower.trans (Nat.le_add_right _ _))

theorem Safe.base (R : Safe P Z b H) : space P r n ≤ (plan P r n b).base :=
  (R.before false).trans ((Nat.add_zero _).le.trans
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))

theorem Safe.both (_R : Safe P Z b H) :
    let T := plan P r n b
    T.support false+r*Rows.stride (n+r) q b+q ≤ T.support true ∧
    T.support true+(n+r)*Rows.stride r q b+q ≤ T.base := by
  intro T
  change T.supportBase+0+r*Rows.stride (n+r) q b+q ≤
      T.supportBase+(r*Rows.stride (n+r) q b+q+1) ∧
    T.support true+(n+r)*Rows.stride r q b+q ≤
      T.support true+((n+r)*Rows.stride r q b+q+1)+1
  omega

theorem Safe.transposition (R : Safe P Z b H) :
    let T := plan P r n b
    Planes.Room b q T.base (middle P r n b) (tile P r n b) H (n+r) r := by
  intro T
  have hl := lane_fit R.room.width
  have old := R.room.old
  have upper := R.roomy
  have pos := (e 0).isLt
  have left : Planes.endSrc T.base q H (n+r) r ≤ middle P r n b := by
    have cap := (pad_fit (q:=q) (m:=n+r) (l:=r) R.room.width
      (by unfold scale;omega) (by unfold scale;omega)).2
    change T.base+_+q ≤ T.base+pad r n q
    rw [Nat.add_assoc];exact Nat.add_le_add_left cap _
  have right : Planes.endDst (middle P r n b) q H (n+r) r ≤ tile P r n b := by
    have cap := (pad_fit (q:=q) (m:=r) (l:=n+r) R.room.width
      (by unfold scale;omega) (by unfold scale;omega)).2
    change middle P r n b+_+q ≤ middle P r n b+pad r n q
    rw [Nat.add_assoc];exact Nat.add_le_add_left cap _
  have margin : scale r n ≤ pad r n q := by
    have hs : 0<scale r n := by unfold scale;omega
    exact (show scale r n ≤ scale r n^3 from
      by simpa using (Nat.pow_le_pow_right hs (show 1≤3 by decide))).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  unfold high at upper
  have sm : pad r n q ≤ middle P r n b := Nat.le_add_left _ _
  have h₁ : middle P r n b ≤ tile P r n b := Nat.le_add_right _ _
  unfold scale at margin hl
  refine ⟨by omega,R.room.hB,by omega,by omega,by omega,by omega,by omega,
    .inl left,.inl (left.trans h₁),.inl right⟩

theorem Safe.source (R : Safe P Z b H) :
    (plan P r n b).base+(n+r)*Rows.stride r q (2^H) ≤ middle P r n b := by
  obtain ⟨l,h⟩ := pad_fit (q:=q) (m:=n+r) (l:=r) R.room.width
    (by unfold scale;omega) (by unfold scale;omega)
  exact Nat.add_le_add_left (l.trans ((Nat.le_add_right _ _).trans h)) _

theorem Safe.target (R : Safe P Z b H) :
    middle P r n b+r*Rows.stride (n+r) q (2^H) ≤ tile P r n b := by
  obtain ⟨l,h⟩ := pad_fit (q:=q) (m:=r) (l:=n+r) R.room.width
    (by unfold scale;omega) (by unfold scale;omega)
  exact Nat.add_le_add_left (l.trans ((Nat.le_add_right _ _).trans h)) _

end WMI.PivotCache.Rebase.Register.Export

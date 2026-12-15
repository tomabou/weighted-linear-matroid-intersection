import WMI.GXCompactPopulate
import WMI.GXActiveOrder
import WMI.PivotReverseMirrorPeriod

/-! # Compact immutable right-priority mirror
The mirror is live only during its Step; a miss discards it before
the verified physical reorder and updates all new order maps. -/
namespace WMI.PivotCache.Rebase.Register.Generic.Echo
open WMI.PivotCache.ReverseMirror WMI.PivotCache.ReverseMirror.Place
open WMI.PivotCache.TwinDual
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
open WMI.PivotCache.Seed WMI.PivotCache.Twin.Journal WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Engines side Book Pins)
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
variable {E F : Type} [Field F] {b q r n H g h d i cap : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b}
  {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {ρ : Equiv.Perm (Fin r)}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {z u u' : Stage c E E}
  {σ : E ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)}
  {es : List Event} {probe : Cmd}

private theorem mirror_between {D : Cache F r (cols r n)}
    (A : Image e ρ D s (Place.u P n) (baseline P n) H hb)
    (R : TwinDual.Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (cap : D.history.length≤r+1) (fr : ∀ z : Word b, Place.start P n≤z.val → z.val<P.cell n → t.mem z=s.mem z) :
    Image e ρ D t (Place.u P n) (baseline P n) H hb := by
  have Z := Place.ordered R hL
  have k := limit_cell P R.old
  have Bfit : baseline P n+cols r n*Rows.stride r q (2^H)≤2^b :=
    (Z.2.2.2.1.trans ((Nat.le_add_right _ _).trans (Z.2.2.2.2.trans ((Nat.le_add_right _ _).trans (k.trans fit)))))
  refine ⟨?_,CrossBlock.BaseTranspose.keep A.base Bfit ?_⟩
  · intro i j l hl
    apply PlaneTerm.enc_keep e _ _ (A.u i j l hl)
    · have Ji : j.val≤r := by have := j.isLt;omega
      have J := Nat.mul_le_mul_right q (Nat.succ_le_succ Ji)
      rw [Nat.succ_mul] at J
      change j.val*q+q≤Start.leftStride q r at J
      have X := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at X
      have X' : r*Start.leftStride q r≤(r+1)*Start.leftStride q r :=
        Nat.mul_le_mul_right _ (Nat.le_succ r)
      have t := Z.2.1.trans ((Nat.le_add_right _ _).trans (Z.2.2.1.trans ((Nat.le_add_right _ _).trans Bfit)))
      omega
    · intro a ax ah
      apply fr
      · unfold Place.u region at ax
        omega
      · have J : j.val*q+q≤Start.leftStride q r := by
          have hj : j.val≤r := by have := j.isLt;omega
          have J := Nat.mul_le_mul_right q (Nat.succ_le_succ hj)
          rw [Nat.succ_mul] at J
          exact J
        have X := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at X
        have L := Z.2.1
        rw [Nat.succ_mul] at L
        have z₀ := Z.2.2.1
        have z₁ := Z.2.2.2.1
        have z₂ := Z.2.2.2.2
        omega
  · intro a sa ea
    apply fr
    · unfold baseline region at sa
      omega
    · exact ea.trans_le (Z.2.2.2.1.trans ((Nat.le_add_right _ _).trans
        (Z.2.2.2.2.trans ((Nat.le_add_right _ _).trans k))))


private theorem maps_between (I : Maps P s r n H ρ) (R : TwinDual.Room P (VBank.Z P r n H perm) H b)
    (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (fr : ∀ a : Word b, stop (VBank.Z P r n H perm) q H≤a.val → a.val<P.cell n → t.mem a=s.mem a) :
    Maps P t r n H ρ := by
  have O := Place.ordered R hL
  have N := limit_cell P R.old
  have uPre : Place.u P n≤stage P n := (Nat.le_add_right _ _).trans O.2.1
  have sPre : stage P n≤baseline P n := (Nat.le_add_right _ _).trans O.2.2.1
  have bPre : baseline P n≤tile P n := (Nat.le_add_right _ _).trans O.2.2.2.1
  have tPre : tile P n≤P.cell n :=
    (Nat.le_add_right _ _).trans (O.2.2.2.2.trans ((Nat.le_add_right _ _).trans N))
  exact map_frame I R hL fit (fun a lo hi=>fr a ((reverse_before R hL).trans lo)
    (hi.trans_le (uPre.trans (sPre.trans (bPre.trans tPre)))))


theorem keep (I : ReverseMirror.Place.Live P B s H hb perm ρ) (sl : B.slack)
    (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (A : Present P (VBank.Z P r n H perm) B t H hb)
    (fr : ∀ a : Word b, stop (VBank.Z P r n H perm) q H≤a.val → a.val<P.cell n → t.mem a=s.mem a) :
    ReverseMirror.Place.Live P B t H hb perm ρ := by
  have cap₀ : (numerical B perm).history.length≤r+1 := by
    have f := sl true
    unfold blockSize at f
    rw [numerical,CrossBlock.permute_length]
    have := Nat.sqrt_le_self r
    omega
  exact ⟨keep_factors I.primal sl hL fit A fr,
    maps_between I.selectors I.primal.axes.room hL fit fr,
    mirror_between I.mirror I.primal.axes.room hL fit cap₀
      (fun a lo hi=>fr a ((reverse_before I.primal.axes.room hL).trans lo) hi)⟩

def Guard (P : Engines e η g h) (H : ℕ) (hb : 2^H≤b)
    (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)) (z : Stage c E E)
    (perm : Shift r n) (B : Book F r n) (s : State b) : Prop :=
  ∃ ρ, ReverseMirror.Place.Live P B s H hb perm ρ ∧ B.slack ∧
    z.ActiveOrder (fun e => ((perm false).symm (π (.inl e))).val) (fun j => (ρ.symm j).val)

theorem hold (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (G : Guard P H hb π z perm B s)
    (fr : ∀ a : Word b, a.val<P.cell n+4 ∨ P.cell n+5+(n+r+r)≤a.val → t.mem a=s.mem a) :
    Guard P H hb π z perm B t := by
  obtain ⟨ρ,I,sl,U⟩ := G
  have h₀ := VBank.axes_top I.primal.axes.room hL
  have h₁ := VBank.top_cell P I.primal.axes.room.old
  have A := keep_below (t:=t) I.primal.axes (fun _ _=>fr _ (.inl (by omega)))
  exact ⟨ρ,keep I sl hL fit A (fun _ _ _=>fr _ (.inl (by omega))),sl,U⟩

end WMI.PivotCache.Rebase.Register.Generic.Echo

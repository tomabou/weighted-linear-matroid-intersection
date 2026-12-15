import WMI.GXExportDispatch

/-! # Physical export at an arbitrary paired-label bijection -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.PivotCache.Rebase.Register.Export
open WMI.StepTranspose WMI.Packed
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V E r → Bool} {M : ℕ} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

namespace Columns
def localView (u : Stage c E E) (side : Bool) := if side then u.q.v₁ else u.q.v₀
def coeff (σ : E ≃ Fin (n+r)) (u : Stage c E E) (side : Bool) :=
  fun (i : Fin (n+r)) (j : Fin r) => (localView u side).grid j (σ.symm i)

theorem numeric (I : Present P Z B s H hb) (empty : B.Empty) (O : Twin.Aligned π σ σ B u)
    (side : Bool) (j : Fin r) (i : Fin (n+r)) :
    (CrossBlock.permute (Z.data side).perm (B.cache side)).base j (ids Z B side i) =
      coeff σ u side i j := by
  have V : Twin.View π σ (B.layout side) (localView u side) := by
    cases side
    · exact O.left
    · exact O.right
  have hc : (B.cache side).history=[] := List.length_eq_zero_iff.mp (empty side)
  have eq : (B.cache side).base=(B.layout side).A := by
    rw [←(I.one side).eval]
    ext l v; simp [Cache.eval,hc]
  rw [CrossBlock.permute_base,ids,Equiv.apply_symm_apply,eq]
  have free := V.free (σ.symm i)
  rw [Equiv.apply_symm_apply] at free
  rw [free,V.field]
  rfl

theorem selectRows (I : Present P Z B s H hb) (empty : B.Empty) (O : Twin.Aligned π σ σ B u)
    (a : Select.Args s (addr r n side) (Z.data side).map (Z.data side).base
      (Rows.stride r q (2^H)) p (n+r))
    (low : stop Z q H ≤ p) (fit : p+(n+r)*Rows.stride r q (2^H) ≤ 2^b) :
    ∃ t, Exec Select.grid s (Select.ticks (n+r) (Rows.stride r q (2^H))) t ∧
      Gather.Outside s t p ((n+r)*Rows.stride r q (2^H)) ∧
      Planes.FieldImage e t p H (n+r) r hb (coeff σ u side) := by
  have R := I.room
  have ha := ((SlotsInit.bounds side r n).2.trans R.slots_low).trans low
  have hb' : 0 < n+r := by have := R.old.pos;omega
  have src := (R.base_end side).trans ((R.revStop side).trans low)
  have hh : Rows.stride r q (2^H) < 2^b := by
    have he := Nat.le_mul_of_pos_left (Rows.stride r q (2^H)) hb'
    have hp : 0<p := (R.old.header.trans_le ((Nat.le_add_right _ _).trans
      (R.slots_low.trans low))).le
    omega
  have room : Select.Room b (addr r n side) (Z.data side).map (Z.data side).base
      (Rows.stride r q (2^H)) p (n+r) (Seed.cols r n) := by
    have upper := R.slots_low.trans low
    have less := R.old.header
    have count := R.old.pos
    refine ⟨?_,(R.mapHi side).trans ((R.bankOrder false).trans ((R.bankStop false).trans low)),
      src,fit,?_,hh⟩
    · unfold Export.addr
      unfold SlotsInit.inv Seed.cols at ha
      omega
    · unfold SlotsInit.stop Seed.cols at upper
      omega
  obtain ⟨t,go,mem,data⟩ := Select.matrix e (ids Z B side) a room (loaded I side)
    (CrossBlock.permute (Z.data side).perm (B.cache side)).base hb (I.one side).base
  exact ⟨_,go,mem,fun i j => (numeric I empty O side j i) ▸ data i j⟩

end Columns

end WMI.PivotCache.Rebase.Register.Generic

import WMI.GXExportRate
import WMI.PivotRegisterDyadic
import WMI.PivotTwinVBank

/-! # Closed physical activation at the committed bank addresses -/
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

variable [DecidableEq F] {C : ℕ} {ρ : ℝ} {orig : State b} {perm : Shift r n}

theorem dispatch (J : Jumped P (PlaceFixed.layout P r n H perm) H hb u z es B s)
    (miss : u.Restart z cap es) (stamp : Stamp u)
    (ha : A.admissible d) (R : Range r n d b) (act : Active m)
    (fit : ptr (P.tier (q+25)) n < 2^b) (D : Dyadic r n H ρ)
    (hC : b≤C*r) (pins : Twin.OuterPins.Image orig s (P.cell n)) :
    ∃ t k, Exec (Register.repair q (e 0).val) s k t ∧
      (k:ℝ) ≤ multiplier q (e 0).val C * L r * heavy r n ρ ∧
      Repriced P (PlaceFixed.layout P r n H perm) H hb z B t ∧ VBank.Live P B t H hb perm ∧
      Twin.OuterPins.Image orig t (P.cell n) ∧ Controls s t ∧
      t.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧
      (∀ j : Word b, j.val<keybase r n → t.mem j=s.mem j) ∧
      (∀ j : Word b, keybase r n+8*(n+r+r) ≤ j.val → j.val<space P r n → t.mem j=s.mem j) := by
  let Z := PlaceFixed.layout P r n H perm
  have gap : stop Z q H+4 ≤ P.cell n :=
    PlaceFixed.stops_before_spill P J.packed.room.old (D.lanes.trans (D.width.trans
      (Nat.le_add_right _ _))) perm
  obtain ⟨k,t,E,fee,control,frame,result⟩ :=
    J.repair ha R act stamp fit (show stop Z q H ≤ P.cell n by omega) (PlaceFixed.key_slot P perm) miss
  have charged := (Nat.cast_le (α:=ℝ) |>.mpr fee).trans
    (repair_cost miss stamp D.width D.lanes hb hC D.ratio D.dense)
  have seed : Seed.limit r n ≤ stop Z q H :=
    (Nat.le_add_right _ _).trans J.packed.room.slots_low
  have cap := tape_low r n
  obtain ⟨_,base⟩ := J.base
  have hspace := base.limit
  have hp : P.cell n+4 < space P r n := by unfold space;omega
  refine ⟨t,k,E,charged,result,VBank.initial result.packed result.empty,
    pins.move ?_ (by omega),control,?_,fun j hj => frame j (by omega) (.inl hj),
    fun j lo hi => frame j hi (.inr lo)⟩
  · intro w lw hw
    exact frame _ (by omega) (.inr (by omega))
  · exact frame _ (by rw [word_exact (hp.trans hspace)];exact hp)
      (.inr (by rw [word_exact (hp.trans hspace)];omega))


end WMI.PivotCache.Rebase.Register.Export

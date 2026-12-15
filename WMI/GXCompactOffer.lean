import WMI.GXCompactLap

/-! # Geometric trial job to the exact compact lap charge -/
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

open WMI.Search.Cut
variable {ℓ N : ℕ} {reorder : Cmd} {Γ K A : ℝ} {hb₀ : 2^0≤b}
set_option maxHeartbeats 2600000


variable [DecidableEq E] [DecidableEq F] {setup left right : Cmd}

/-- Fitting the scalar branch into the same charge interface does not
give any advice about caps to the running machine. Only a geometric
bound on the launcher's actual trials is used. -/
def SearchWork (P : Engines e η g h) (Z : TwinDual.Layout r n) (u : Stage c E E)
    (s : State b) (setup left right : Cmd) (y : ℕ) (K : ℝ) : Prop :=
  ∀ t, ArchiveStart P Z s t →
    ∃ J : Trials.Job, Stage.Launch u (s.reg 141).val t (SlotsInit.index false r n)
      (keybase r n) (ptr y n) J setup left right ∧
    ∀ a, a≤r.log2+1 → (u.liveEntry (s.reg 141).val).accepted r u.q.labels.length=capAt r a →
      (∀ j<a,2^j<r) → (Trials.spent J (a+1) : ℝ) ≤
        K * Real.sqrt ((u.liveEntry (s.reg 141).val).accepted r u.q.labels.length : ℝ)

theorem offer (U : Page P H hb π σ perm ℓ y j f u B s)
    (lease : P.cell n+5+(n+r+r)≤ptr y n) (lanes : 2^H≤n+2)
    (work : SearchWork P (VBank.Z P r n H perm) u s setup left right y K)
    (entry : u.dispatch=some (cap,es)) :
    ∃ D : Delivery (n:=n) P (online 8 setup left right) s u,
      TwinDual.Generic.Reserved D (VBank.Z P r n H perm) H ∧
      TraceCost D y j (Resident.admin P r n y j) K := by
  have W := U.live.axes
  have addr := PlaceFixed.key_slot (H:=H) P perm
  have gap := (VBank.axes_top W.room lanes).trans ((Nat.le_add_right _ _).trans
    (VBank.top_cell P W.room.old))
  obtain ⟨t,go,tag⟩ := shielded W addr U.output.lhs U.output.mask
  obtain ⟨J,L,price⟩ := work t tag
  obtain ⟨D,a,eq,_,_,S,bill,bound,accept,failed⟩ := submit W U.cursor gap lease go tag L
  have paid := price a bound accept failed
  have high := u.receipt_size entry W.room.old.pos
  rw [U.stamp.length] at high paid
  have len := (u.live_total W.room.old.pos D.cur entry).2.2
  have size : (answer (u.liveEntry D.lo).tape).length ≤ Stage.eventMax r (n+r) := by
    rw [len,List.length_append] at high
    omega
  have ok : sessionFee D y j ≤ overhead P.reserve 8 y j r n+Trials.spent J (a+1) := by
    unfold sessionFee TwinDual.Generic.parserFee TwinDual.Generic.preparationFee overhead
    omega
  have x := Nat.cast_le (α:=ℝ) |>.mpr ok
  refine ⟨D,S,eq,?_⟩
  rw [Nat.cast_add] at x
  unfold ScaleLoop.tariff Resident.admin
  linarith only [x,paid]

end WMI.PivotCache.Rebase.Register.Generic

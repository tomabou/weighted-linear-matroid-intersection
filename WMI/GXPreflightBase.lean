import WMI.GXPreflightTotal
import WMI.GXEchoFrame
import WMI.SearchClinicProject
import WMI.SearchClinicFields

/-! # The resident frozen order beneath an adaptive trial -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Cost.PriceWidth WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.GX.Net.Physical.Book.Link.Build
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd N ℓ : ℕ}
  {s t v : State b} {E : Type} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {side : Bool} {probe : Cmd} {B : Twin.Book F r n}
  {f : V E r → Bool} {perm : Shift r n} {Z : TwinDual.Layout r n} {hb : 2^H≤b}
set_option maxHeartbeats 1800000

variable {start stride : ℕ}

open WMI.Search.LeafCursor WMI.Search.Nested.Dispatch
open WMI.Search.Build (Grid Breaks ModeImage)
open WMI.Search.Build.ModeInput
variable [DecidableEq E] [DecidableEq F] {arc hh : ℕ} {G : Search.Build.Grid b} {xs : List Cuts.Key}

open WMI.Search.Build.Band WMI.GX.Net.Lane
variable {ρ : Equiv.Perm (Fin r)} {pts : List Native.Point} {cs : List ℕ}
set_option maxRecDepth 4096

/-- Relating the reverse mirror and mutable masks to the slot maps. -/
structure Base (P : Engines e η g h) (H : ℕ) (hb : 2^H≤b) (perm : Shift r n)
    (u : Stage c E E) (B : Twin.Book F r n) (π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n))
    (σ : E ≃ Fin (n+r)) (ρ : Equiv.Perm (Fin r)) (s : State b) : Prop where
  live : ReverseMirror.Place.Live P B s H hb perm ρ
  slack : B.slack
  aligned : Twin.Aligned π σ σ B u
  active : u.ActiveOrder (fun e => ((perm false).symm (π (.inl e))).val) (fun j => (ρ.symm j).val)
  mask : Mark.Generic.Image (σ:=σ) s (P.cell n+5) u

omit [DecidableEq E] [DecidableEq F] in
theorem ofPage (U : Generic.Page P H hb π σ perm ℓ y j f u B s)
    (W : Generic.Echo.Guard P H hb π u perm B s) :
    ∃ ρ, Base P H hb perm u B π σ ρ s := by
  obtain ⟨ρ,I,S,O⟩ := W
  exact ⟨ρ,I,S,U.aligned,O,U.mark⟩

omit [DecidableEq E] [DecidableEq F] in
theorem Base.keep (W : Base P H hb perm u B π σ ρ s) (hL : 2^H≤n+2)
    (fit : P.cell n+5+(n+r+r)≤2^b)
    (frame : ∀ x : Word b, x.val<P.cell n+5+(n+r+r) → t.mem x=s.mem x) :
    Base P H hb perm u B π σ ρ t := by
  have ht := VBank.axes_top W.live.primal.axes.room hL
  have hc := VBank.top_cell P W.live.primal.axes.room.old
  have A := keep_below (t:=t) W.live.primal.axes (fun _ _=>frame _ (by omega))
  exact ⟨Generic.Echo.keep W.live W.slack hL (by omega) A (fun _ _ _=>frame _ (by omega)),
    W.slack,W.aligned,W.active,W.mask.frame fit (fun _ _ hx=>frame _ hx)⟩

omit [DecidableEq E] [DecidableEq F] in
theorem Base.space (W : Base P H hb perm u B π σ ρ s) (hL : 2^H≤n+2)
    (low : P.cell n+5+(n+r+r)≤lo) (fit : Clinic.head lo r n<2^b)
    (big : 1<b) :
    Machine.Space b (Clinic.beginSlots lo r n) r n (P.cell n+5)
      ((VBank.Z P r n H perm).data false).map ((VBank.Z P r n H perm).data true).map
      (SlotsInit.index true r n) (ReverseMirror.Place.map P n) (SlotsInit.inv false r n) := by
  have R := W.live.primal.axes.room
  have cap := (VBank.axes_top R hL).trans (le_trans (Nat.le_add_right _ _) (VBank.top_cell P R.old))
  have low' := R.slots_low.trans cap
  have start := ((R.bankOrder false).trans (R.bankStop false)).trans cap
  have lhs := SlotsInit.bounds false r n
  have rhs := SlotsInit.bounds true r n
  have hl := (ReverseMirror.Place.selectors_end R hL).1
  have hr := ReverseMirror.Place.limit_cell P R.old
  have top : ReverseMirror.Place.map P n+r≤P.cell n := by
    unfold ReverseMirror.Place.limit ReverseMirror.Place.region at hr
    unfold ReverseMirror.Place.u ReverseMirror.Place.region at hl
    omega
  have a := R.mapHi false
  have b := R.mapHi true
  unfold Clinic.head at fit
  refine ⟨?_,?_,?_,?_,?_,?_,?_,big⟩
  all_goals
    try unfold Machine.endAt Machine.bank
    try unfold SlotsInit.inv
    unfold Clinic.beginSlots Clinic.off
    unfold Seed.cols at *
    omega

omit [DecidableEq E] [DecidableEq F] in
theorem Base.marks (W : Base P H hb perm u B π σ ρ s) :
    WMI.Search.Build.Band.Marks u σ s (P.cell n+5) := by
  refine ⟨W.mask.left,fun j=>?_⟩
  rw [Nat.add_assoc (P.cell n+5)]
  exact W.mask.right j

end WMI.PivotCache.Rebase.Register.Preflight

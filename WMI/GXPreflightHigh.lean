import WMI.GXPreflightSupplier
import WMI.GXCompactHigh

/-! # Width-derived journal supplier, sharing the cap preflight -/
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

open WMI.Search.Build.Rebase.DynamicLayout 
variable {w : ℕ}

open WMI.Search.Build.Rebase
variable {queue α : ℕ} {twins : ℕ→ℕ→WMI.Search.Dual.Twin b}
    {J : Trials.Job} {D : WMI.Search.Build.Rebase.Map b} {left right : Cmd}
    {fee₁ : ℕ→ℕ} {keys : ℕ→ℕ}

/-- Construct the cap prefix for the *same* job consumed by the
recursive search, preserving its seed archive and both cap bounds. -/
theorem high_supplier (A : Base P H hb perm u B π σ ρ s)
    (M : Resident u B f π σ s) (hL : 2^H≤n+2)
    (low : P.cell n+5+(n+r+r)≤p) (span : Radix.baseBits (2*Seed.cols r n)*8≤b)
    (ar : Generic.QueueStart P (VBank.Z P r n H perm) s t)
    (first : p+3*r=arc)
    (key : keys=cutAt u B f M.stored.labels)
    (geom : D=physical r (Keys r n) (Window b r n) w (arc+5) keys twins)
    (job : J=D.dynamic u α p (arc+5) queue e left right (fees (fun _=>cost P w r n b) fee₁))
    (fit : Fits D J (mass r (Keys r n))) :
    Chamber u D t e left right (prime P w) p (arc+5) queue α (fun _=> cost P w r n b) fee₁
      (Loaded P H hb w perm u B π σ ρ J p arc α keys twins) := by
  have lim : Limits b r n arc w r := by
    subst D J
    exact Limits.from _ _ fit rfl le_rfl
  have I := A.live.primal.axes.room
  have gap := I.slots_low.trans (VBank.axes_top I hL)
  have U := VBank.top_cell P I.old
  have bound := lim.limit
  have le : arc+5≤entry b r n arc w r := Nat.le_add_right _ _
  have A' := A.keep (t:=execute Generic.queueLift s) hL (by omega) (fun _ _=>rfl)
  have M' := M.keep (t:=execute Generic.queueLift s) (by omega) (fun _ _=>rfl)
  exact supplier A' M' hL low span ar.aligned first key geom job fit

end WMI.PivotCache.Rebase.Register.Preflight

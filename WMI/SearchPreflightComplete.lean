import WMI.SearchPreflightNative
import WMI.SearchClinicStroke

/-! Fully supplied native search: no user-supplied per-cap panels or
preprocessing routine. Both widths use this same fitted epoch. -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Cost WMI.Contract WMI.Search WMI.Search.Cut
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Lane
open WMI.PivotCache.Seed WMI.PivotCache.TwinDual WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.Search.Build.Rebase WMI.Search.Build.Rebase.DynamicLayout
open WMI.Search.Build.Band WMI.Search.Build.TrialRate

variable {K E : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {b r n q γ γ' H lo g y e exp cw : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Stage c E E} {enc : K ≃ Fin q} {η time : ℝ}
variable {P : Engines enc η γ γ'} {hb : 2^H≤b}
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)} {ρ : Equiv.Perm (Fin r)}
variable {Bk : Twin.Book K r n} {perm : Shift r n}
variable {mul : Cmd} {s t : State b} {f : V E r → Bool}
noncomputable section

set_option maxHeartbeats 2400000 in
theorem concrete_trial (S : Base P H hb perm A Bk π σ ρ s) (M : Resident A Bk f π σ s)
    (ar : Generic.QueueStart P (VBank.Z P r n H perm) s t)
    (src : Generic.Source A t n lo (ptr y n))
    (hL : 2^H≤n+2) (hn : r≤n) (hy : 1≤y)
    (span : Radix.baseBits (2*cols r n)*8≤b) (low : P.cell n+5+(n+r+r)≤ptr y n)
    (width : wordBits (DynamicLayout.degree g y+2) (Window b r n)≤b)
    (lanes : planes r+1≤b) (displacement : DynamicLayout.degree g y≤exp)
    (kit : Clinic.Kit enc mul g e exp cw r n b time η) :
    Nonempty (CanonicalTrial P A t hb n lo y g 640 g (fun i => (Bk.cache i).history.length)
      (assembled P g) mul mul time) := by
  apply native_trial S M ar src hL hn hy span low width
  intro arc queue keys twins D J fit
  obtain ⟨_,zero,_⟩ := cutAt_spec (u:=A) (B:=Bk) (f:=f) (h:=M.stored.labels)
  exact Clinic.stroke (P:=P) (σ:=σ) (hb:=hb) (X:=S.shape) (y:=y) (lo:=lo) (queue:=queue) (keys:=keys) kit S.shape_tied src.hr hn lanes hL M.stored.labels zero
    hy displacement src.bound fit

end
end WMI.PivotCache.Rebase.Register.Preflight

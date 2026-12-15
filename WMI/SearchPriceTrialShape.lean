import WMI.SearchPriceCutCertificate
import WMI.SearchPriceCanonicalTrial
import WMI.SearchPriceTrialClock
import WMI.SearchClinicMeasure

/-! The canonical trial has the actual frozen Step priority order and
the actual per-cap native launcher. No additional mathematical slot
oracle is supplied to either orientation. -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.RAM WMI.Packed WMI.Search WMI.Search.Cut WMI.Search.Build
open WMI.Search.Build.TrialRate WMI.Search.Build.Rebase
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Contract WMI.Cost
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual WMI.PivotCache.Bank
noncomputable section

variable {F E : Type} [Field F] [DecidableEq E] [DecidableEq F]
variable {b r n H q g j w T gBox cw Q lo y base queue : ℕ}
variable {e : F ≃ Fin q} {η time : ℝ} {P : Engines e η g j}
variable {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u : Stage c E E}
variable {s t : State b} {hb : 2^H≤b} {preflight left right : Cmd}
variable {B : Twin.Book F r n} {perm : Shift r n}
variable {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {σ : E ≃ Fin (n+r)} {ρ : Equiv.Perm (Fin r)}
variable {f : V E r→Bool} {labels : u.q.labels.length=n+r}

def Base.shape (A : Base P H hb perm u B π σ ρ s) : BandTwin.Shape u n := by
  let Z := VBank.Z P r n H perm
  let pos : Bool→Node→ℕ := fun i => if i then (Band.right u ρ).pos else (Band.left u π Z).pos
  refine ⟨pos,?_⟩
  intro i
  cases i
  · change Band.Ascending u false (Seed.cols r n) (Band.left u π Z).pos
    exact Band.active_left (Band.left_index u π Z) A.active
  · change Band.Ascending u true r (Band.right u ρ).pos
    exact Band.active_right (π:=π) (Z:=Z) (Band.right_index u ρ) A.active

omit [DecidableEq E] [DecidableEq F] in
theorem Base.shape_tied (A : Base P H hb perm u B π σ ρ s) :
    Band.Clinic.Tied A.shape π (VBank.Z P r n H perm) ρ := ⟨rfl,rfl⟩

theorem Base.canonical_trial
    (A : Base P H hb perm u B π σ ρ s) (M : Resident u B f π σ s)
    (fee : ℕ→ℕ)
    (grow : ∀ h, 0<h → h≤r → fee h≤canonicalPre P w r n b T)
    (launch :
      let D := BandTwin.layout A.shape e hb gBox base (cutAt u B f M.stored.labels)
        (fun side => (B.cache side).history.length) time η
      Stage.Launch u lo t (SlotsInit.index false r n) (keybase r n) (ptr y n)
        (D.dynamic u lo (ptr y n) base queue e left right fee)
        (prepare preflight) (Gather.Numeric.command false e left) (Gather.Tall.probe e right)) :
    Nonempty (CanonicalTrial P u t hb n lo y w T gBox (fun side => (B.cache side).history.length)
      preflight left right time) := by
  obtain ⟨mono,zero,top⟩ := cutAt_spec (u:=u) (B:=B) (f:=f) (h:=M.stored.labels)
  refine ⟨⟨A.shape,cutAt u B f M.stored.labels,mono,zero,top,base,queue,?_⟩⟩
  exact launch.reclock_dynamic _ _ _ _ _ _ grow

end
end WMI.PivotCache.Rebase.Register.Preflight

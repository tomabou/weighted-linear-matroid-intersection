import WMI.SearchClinicLoaded
import WMI.SearchPreflightFinish

/-! # No external callback: every feasible cap executes both orientations -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Packed.Walk WMI.Search.Splice WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.PivotCache WMI.GX.Net.Lane
open WMI.Search.Gather
variable {b a p n l k q i j r d w g h o N H out start line target addr amount : ℕ}
variable {s t u v : State b} {side : Bool} {M : Meta} {B : Panel b}
variable {K : Type} [Field K] {enc : K ≃ Fin q} {C : Slots b} {T : Numeric.Warp}
variable {xs : ℕ → Stripe.Item} {charge : ℕ → ℕ → ℕ}

open WMI.PivotCache.Seed
variable {tags selectors prices active bankSrc width : ℕ}

variable {γ γ' io : ℕ} {η time : ℝ} {P : Twin.Engines enc η γ γ'}
variable {Bk : Twin.Book K r n} {perm : Bool → Equiv.Perm (Fin (cols r n))}
variable {hb : 2^H≤b}

open WMI.Search.Build.Rebase.DynamicLayout WMI.PivotCache.TwinDual
variable {E : Type} {D₀ D₁ : Matrix (Fin r) E K} {c : WMI.GX.Scale D₀ D₁}
variable {A : WMI.GX.Net.Priority.Stage c E E}
variable [DecidableEq E] [DecidableEq K]
variable {π : (E ⊕ Fin r) ≃ Fin (cols r n)} {σ : E ≃ Fin (n+r)}
variable {ρ : Equiv.Perm (Fin r)} {X : BandTwin.Shape A n}
variable {G : Grid b} {lo hi : ℕ} {δ : ℝ} {keys : ℕ → ℕ}
noncomputable section

variable {U : ℕ} {cs : List ℕ}
set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

open WMI.PivotCache.Rebase.Register.Preflight WMI.Contract
variable {base cap e exp cw pc : ℕ} {mul : Cmd} {caps : Budget}

variable {arc z α : ℕ} {J : Trials.Job}

open WMI.Search.Build.Rebase WMI.PivotCache.Bank
variable {y queue : ℕ}

theorem stroke (kit : Kit enc mul g e exp cw r n b time δ)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (hr : 0<r) (hn : r≤n) (lanes : planes r+1≤b) (lane : 2^H≤n+2)
    (len : A.q.labels.length=n+r) (zero : keys 0=0)
    (dy : 1≤y) (degree : Rebase.DynamicLayout.degree g y≤exp)
    (bound : A.q.labels.length*r+2*r<2^b)
    (fit : let arc := ptr y n+3*r
      let D := layoutFor enc X hb Bk g (arc+5) keys time δ
      let J := D.dynamic A lo (ptr y n) (arc+5) queue enc mul mul
        (fees (fun _ => WMI.PivotCache.Rebase.Register.Preflight.cost P g r n b) (fun _ => pay r n+28))
      Fits D J (mass r (cols r n))) :
    let arc := ptr y n+3*r
    let twins := BandTwin.twin X enc hb g (arc+5) keys (fun i => (Bk.cache i).history.length) time δ
    let D := layoutFor enc X hb Bk g (arc+5) keys time δ
    let J := D.dynamic A lo (ptr y n) (arc+5) queue enc mul mul
      (fees (fun _ => WMI.PivotCache.Rebase.Register.Preflight.cost P g r n b) (fun _ => pay r n+28))
    PanelPhase P A π ρ Bk (VBank.Z P r n H perm) D mul mul (panels q (enc 0).val)
      H (ReverseMirror.Place.u P n) (ReverseMirror.Place.baseline P n)
      (mass r (cols r n)) (ptr y n) (arc+5) queue lo (fun _ => WMI.PivotCache.Rebase.Register.Preflight.cost P g r n b)
      (fun _ => pay r n+28) (Loaded P H hb g perm A Bk π σ ρ J (ptr y n) arc lo keys twins) := by
  intro arc twins D J
  have capFit : ∀ h, 0<h → h≤r → ∀ i, normal r A.q.labels.length h i<2^b := by
    intro h _ le i
    have product := Nat.le_mul_of_pos_right A.q.labels.length hr
    cases i
    · change h<2^b;omega
    · exact (Trials.normal_right_le hr le).trans_lt (by omega)
  apply sealed_panel (middleFee:=fun _ => pay r n) (twins:=twins) (keys:=keys)
    (w:=g) (arc:=arc) (fun _ _ => rfl) rfl capFit
  intro _ _ h _ le s info
  exact loaded_middle (J:=J) (p:=ptr y n) (arc:=arc) (α:=lo) kit T hr hn lanes lane len zero
    dy le_rfl degree fit rfl rfl le info

end
end WMI.Search.Build.Band.Clinic

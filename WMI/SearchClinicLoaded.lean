import WMI.SearchClinicPost
import WMI.SearchClinicCapacity
import WMI.SearchDynamicWork

/-! # From the true cap-local archive through all rank, stripe, and numerical decks -/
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

variable {y : ℕ}

theorem loaded_middle
    (kit : Kit enc mul g e exp cw r n b time δ)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (hr : 0<r) (hn : r≤n) (lanes : planes r+1≤b) (lane : 2^H≤n+2)
    (len : A.q.labels.length=n+r) (zero : keys 0=0)
    (dy : 1≤y) (origin : arc+5≤(n+2)^y+3*r+5) (degree : Rebase.DynamicLayout.degree g y≤exp)
    (fit : Rebase.Fits (layoutFor enc X hb Bk g (arc+5) keys time δ) J (mass r (cols r n)))
    (first : J.base=arc+5) (rows : J.r=r) (le : cap≤r)
    (info : Loaded P H hb g perm A Bk π σ ρ J p arc α keys
        (BandTwin.twin X enc hb g (arc+5) keys (fun side => (Bk.cache side).history.length)
          time δ) cap s) :
    let D := layoutFor enc X hb Bk g (arc+5) keys time δ
    let G := D.mobile (arc+5) cap
    let a := arc+5+D.stride*cap
    ∃ t k, Exec (middle q (enc 0).val) s k t ∧ k≤pay r n ∧
      Zone Trials.shield (beginSlots a r n) (D.pc (arc+5) cap) s t ∧
      (∀ i, carriedPanel i → stable i → t.reg i=s.reg i) ∧
      ∀ v : State b, (∀ j : Word b, j.val<D.pc (arc+5) cap → v.mem j=t.mem j) →
        (∀ i, Trials.shield i → v.reg i=t.reg i) →
        ResidentPlan P A π ρ Bk (VBank.Z P r n H perm) v G mul mul
          (normal r A.q.labels.length cap) H (ReverseMirror.Place.u P n)
          (ReverseMirror.Place.baseline P n) (mass r (cols r n))
          (D.start (arc+5) cap) (D.pc (arc+5) cap) := by
  intro D G a
  obtain ⟨cs,pr⟩ := info.primed
  have primed : Primed P H g perm A Bk π σ ρ s G a cs := pr
  have size : Sized G (mass r (cols r n)) (D.start (arc+5) cap) :=
    (capacity_canonical fit first (show cap≤J.r by rw [rows];exact le)
      primed.request.input.inc primed.request.input.small).1
  have disp : G.out (D.start (arc+5) cap)≤(cols r n+b+2)^exp :=
    displacement (X:=X) (enc:=enc) (hb:=hb) (Bk:=Bk) (keys:=keys) (time:=time) (η:=δ)
      hr hn dy le origin degree
  have high : a+count r (cols r n) b<2^b := by
    have bound : a+Rebase.DynamicLayout.extent r (cols r n) b (cols r n+b) g < 2^b :=
      info.high.limit
    unfold Rebase.DynamicLayout.extent at bound;omega
  obtain ⟨t,k,run,fee,zone,reg,done⟩ := ready_roster primed T lanes high hb time δ hr hn size rfl rfl
  have capSmall : ∀ side, normal r A.q.labels.length cap side≤cols r n := by
    intro side
    cases side
    · change cap≤cols r n
      unfold WMI.PivotCache.Seed.cols;omega
    · exact (Trials.normal_right_le hr le).trans (by rw [len];unfold WMI.PivotCache.Seed.cols;omega)
  exact ⟨t,k,run,fee,zone,reg,fun _ low keep =>
    post (cap:=cap) (base:=arc+5) (keys:=keys) kit T primed info.resident lane capSmall
      ⟨size,disp⟩ zero len done zone low keep⟩

end
end WMI.Search.Build.Band.Clinic

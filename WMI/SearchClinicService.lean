import WMI.SearchClinicInterior
import WMI.SearchNavPanelBudget

/-! # The navigation service is executed by a single fixed command -/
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


def Done (P : Twin.Engines enc η γ γ') (Bk : Twin.Book K r n)
    (perm : Bool → Equiv.Perm (Fin (cols r n))) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (ρ : Equiv.Perm (Fin r)) (X : BandTwin.Shape A n) (hb : 2^H≤b)
    (g a : ℕ) (G : Grid b) (d : ℕ) (time δ : ℝ) (i : ℕ) (s : State b) :=
  Coords b r n (recordAt a r n b i) ∧
  ∃ h j p, PlaceAt G d (h+1) j p ∧ i=j+2^h ∧
    Footprint P Bk perm π ρ X hb g a (leftBase G p h) (recordAt a r n b i)
      (G.cut j) (G.cut i) time δ s

theorem afterHeaders (a r n b : ℕ) :
    Nav.Sweep.addr (a+headerDelta r (cols r n)) (headerStride r (cols r n) b) (Cuts.total r)
      ≤a+count r (cols r n) b := by
  unfold Nav.Sweep.addr count
  rw [Nat.mul_comm (Cuts.total r)]
  omega

theorem emit_room (i : ℕ) (hi : i<Cuts.total r)
    (wide : 1<b) (lanes : planes r+1≤b) (room : a+count r (cols r n) b<2^b) :
    Coords b r n (recordAt a r n b i) := by
  have E := header_in r (cols r n) b a 0 i hi
  rw [Nat.add_zero] at E
  exact ⟨lanes,wide,by unfold recordAt;omega⟩

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

theorem emit_service (R : Roster P Bk perm s a H g)
    (V : View A π (VBank.Z P r n H perm) ρ Bk s a (P.cell n+5)
      (ReverseMirror.Place.map P n) (Cuts.total r) G.cut)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (aligned : Twin.Aligned π σ σ Bk A) (length : Cuts.total r≤2*cols r n)
    (height : G.height=Cuts.height r) (mono : Monotone G.cut)
    (wide : 1<b) (lanes : planes r+1≤b) (room : a+count r (cols r n) b<2^b)
    (hb : 2^H≤b) (time δ : ℝ) (d : ℕ) :
    Nav.Sweep.Service G d (a+headerDelta r (cols r n)) (headerStride r (cols r n) b)
      s carriedPanel (Done P Bk perm π ρ X hb g a G d time δ) (inner q (enc 0).val)
      (Nav.Sweep.stripeFee G d 640 (planes r) (2^H) (BandTwin.first X)) := by
  refine ⟨byNav,?_,?_⟩
  · intro t i h j p _ limit loc eq out mem keep
    have R' := R.keep (t:=t) (fun z hz => keep _ (.inr (.inr (.inr hz))))
    have bound : head a r n<2^b := by unfold head;unfold count headerDelta at room;omega
    have V' := V.keep (t:=t) aligned bound length (fun z hz =>
      mem _ (.inl (hz.trans_le (record_low (i:=1) (b:=b)))))
    have hi : i<Cuts.total r := by rw [height] at limit;exact limit
    have fit := emit_room i hi wide lanes room
    obtain ⟨v,k,go,le,F,kp,fr⟩ := interior R' V' T aligned length out.index out.low
      out.line (by rw [eq];exact Nat.le_add_right _ _) hi mono fit hb time δ
    refine ⟨_,_,go,?_,⟨fit,h,j,p,loc,eq,F⟩,?_,fun x hx => kp x (byPanel _ hx)⟩
    · unfold Nav.Sweep.stripeFee
      rw [eq,Nav.Sweep.extent_at loc,Nav.Sweep.extent_at loc]
      rw [eq] at le
      exact le
    · intro z hz
      rw [Nav.Sweep.addr_succ] at hz
      exact fr _ hz
  · intro t v i done _ fr
    obtain ⟨fit,h,j,p,loc,eq,F⟩ := done
    exact ⟨fit,h,j,p,loc,eq,F.keep fit (fun z hz => fr z (by rw [Nav.Sweep.addr_succ];exact hz))⟩

end
end WMI.Search.Build.Band.Clinic

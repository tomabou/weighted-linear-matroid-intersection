import WMI.SearchClinicService

/-! # The complete emitted panel deck and its real measured bound -/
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


def Complete (P : Twin.Engines enc η γ γ') (Bk : Twin.Book K r n)
    (perm : Bool → Equiv.Perm (Fin (cols r n))) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (ρ : Equiv.Perm (Fin r)) (X : BandTwin.Shape A n) (hb : 2^H≤b)
    (g a : ℕ) (G : Grid b) (d : ℕ) (time δ : ℝ) (s : State b) :=
  ∀ h j p, PlaceAt G d (h+1) j p →
    Footprint P Bk perm π ρ X hb g a (leftBase G p h) (recordAt a r n b (j+2^h))
      (G.cut j) (G.cut (j+2^h)) time δ s

theorem mid_lt (loc : PlaceAt G d (h+1) j p) :
    0<j+2^h ∧ j+2^h<2^G.height := by
  have H := loc.between.1
  rw [Nat.pow_succ] at H
  have := Nat.two_pow_pos h
  omega

theorem swept (R : Roster P Bk perm s a H g)
    (V : View A π (VBank.Z P r n H perm) ρ Bk s a (P.cell n+5)
      (ReverseMirror.Place.map P n) (Cuts.total r) G.cut)
    (T : Tied X π (VBank.Z P r n H perm) ρ)
    (aligned : Twin.Aligned π σ σ Bk A) (length : Cuts.total r≤2*cols r n)
    (height : G.height=Cuts.height r) (mono : Monotone G.cut)
    (wide : 1<b) (lanes : planes r+1≤b) (room : a+count r (cols r n) b<2^b)
    (hb : 2^H≤b) (time δ : ℝ) (hr : 0<r) (hn : r≤n)
    (size : Sized G U d) (hs : Nav.Sweep.Start G s d) :
    ∃ t k, Exec (Nav.Sweep.code (inner q (enc 0).val)) s k t ∧
      k≤(1800+4*640)*n*((r+2).log2+1)^2 ∧
      (∀ i, carriedPanel i → t.reg i=s.reg i) ∧
      (∀ z : Word b, z.val<head a r n ∨ a+count r (cols r n) b≤z.val → t.mem z=s.mem z) ∧
      ∀ v : State b, (∀ z : Word b, z.val<a+count r (cols r n) b → v.mem z=t.mem z) →
        Complete P Bk perm π ρ X hb g a G d time δ v := by
  have service := emit_service R V T aligned length height mono wide lanes room hb time δ d
  have limit : 2^G.height=Cuts.total r := by rw [height];rfl
  have fit : 2^G.height<2^b := by
    have C := Nat.mul_le_mul_right (Cuts.total r) (show 1≤headerStride r (cols r n) b by
      unfold headerStride;omega)
    rw [Nat.one_mul] at C
    unfold count at room;omega
  obtain ⟨t,k,go,bound,_,done,pin,fr⟩ := Nav.Sweep.run service size hs fit
  have left := (Nat.sub_le (BandTwin.first X false (G.cut 0))
    (BandTwin.first X false (G.cut (2^G.height)))).trans (first_small X false _)
  have right : BandTwin.first X true (G.cut 0)≤r :=
    Band.first_le (w:=BandTwin.width r n true)
  have fees := Nav.Sweep.stripe_budget G d 640 (2^H) (BandTwin.first X)
    mono (BandTwin.first_anti X) (Nat.two_pow_pos _) hr hn height
    (by unfold WMI.PivotCache.Seed.cols at left;omega) ((Nat.sub_le _ _).trans right)
  refine ⟨_,_,go,bound.trans fees,pin,?_,?_⟩
  · intro z hz
    apply fr
    rw [limit]
    rcases hz with hw|hw
    · exact .inl (hw.trans_le record_low)
    · exact .inr ((afterHeaders a r n b).trans hw)
  · intro v saved h j p loc
    obtain ⟨lo,hi⟩ := mid_lt loc
    obtain ⟨I,h',j',p',loc',eq,F⟩ := done _ lo hi
    obtain ⟨he,je,pe⟩ := Nav.midpoint_unique loc loc' eq
    subst h' j' p'
    have cap := header_in r (cols r n) b a 0 (j+2^h) (by rw [←limit];exact hi)
    rw [Nat.add_zero] at cap
    exact F.keep I (fun z hz => saved _ (by unfold recordAt at hz;omega))

end
end WMI.Search.Build.Band.Clinic

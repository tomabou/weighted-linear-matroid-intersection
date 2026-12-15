import WMI.SearchBandSlotRoom
import WMI.SearchClinicImprint
import WMI.SearchClinicTwin

/-! # Per-node physical resident image shared with both numerical consumers -/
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


def offsetItems (A : WMI.GX.Net.Priority.Stage c E E)
    (π : (E ⊕ Fin r) ≃ Fin (cols r n)) (Z : TwinDual.Layout r n)
    (ρ : Equiv.Perm (Fin r)) (side : Bool) (start : ℕ) (i : ℕ) : Stripe.Item :=
  if side then (Band.right A ρ).items (start+i) else (Band.left A π Z).items (start+i)

def srcBase (a r n : ℕ) (side : Bool) := if side then rightStart a r n else off a r n 110

def field (enc : K ≃ Fin q) (X : BandTwin.Shape A n) (side : Bool) (hb : 2^H≤b)
    (g line addr lo hi hist : ℕ) (time δ : ℝ) :=
  BandTwin.makePanel enc X side hb g (Suffix.pointer line (cols r n+b) g side)
    (labels addr (cols r n) b r side) lo hi hist time δ

def Foot (P : Twin.Engines enc η γ γ') (Bk : Twin.Book K r n)
    (perm : Bool → Equiv.Perm (Fin (cols r n))) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (ρ : Equiv.Perm (Fin r)) (X : BandTwin.Shape A n) (hb : 2^H≤b)
    (g a line addr lo hi : ℕ) (time δ : ℝ) (side : Bool) (s : State b) : Prop :=
  let y := BandTwin.first X side hi
  let k := (Bk.cache side).history.length
  let M := hmeta addr (cols r n) b r (cols r n+b) g line (srcBase a r n side) side
  let B := field enc X side hb g line addr lo hi k time δ
  Single M B side addr (BandTwin.first X side lo-y) k
    (warp P perm H line (cols r n+b) g (off a r n 103) y side)
    (offsetItems A π (VBank.Z P r n H perm) ρ side y) s

def Footprint (P : Twin.Engines enc η γ γ') (Bk : Twin.Book K r n)
    (perm : Bool → Equiv.Perm (Fin (cols r n))) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (ρ : Equiv.Perm (Fin r)) (X : BandTwin.Shape A n) (hb : 2^H≤b)
    (g a line addr lo hi : ℕ) (time δ : ℝ) (s : State b) : Prop :=
  let fst := field enc X false hb g line addr lo hi (Bk.cache false).history.length time δ
  let snd := field enc X true hb g line addr lo hi (Bk.cache true).history.length time δ
  let ext := PanelLease.extent (cols r n+b) g
  Lanes.Written s addr ((⟨addr,line+ext,fst,snd⟩:Dual.Twin b).header (line+2*ext)) ∧
    ∀ side, Foot P Bk perm π ρ X hb g a line addr lo hi time δ side s

end
end WMI.Search.Build.Band.Clinic

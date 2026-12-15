import WMI.SearchBandScan
import WMI.SearchStripeReady

/-!
# Reconstruct both typed axes from the five native passes
-/
namespace WMI.Search.Build.Band
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}
variable {a p q h d e u g : ℕ} {s t : State b} {X : Axis A side w}
variable {σ : F₀ ≃ Fin (n+r)} {τ : F₁ ≃ Fin (n+r)} {Bk : Twin.Book K r n}
variable {hb : 2^H≤b}
open WMI.Search.Gather


open Machine
variable {maskBase mapL mapR basic fwd inv : ℕ}

structure Marks (A : Priority.Stage c F₀ F₁) (σ : F₀ ≃ Fin (n+r))
    (s : State b) (base : ℕ) : Prop where
  left : ∀ j, s.mem (word b (base+(σ j).val))=
    word b (!A.q.mask false (A.p.tag (A.q.v₀.free j))).toNat
  right : ∀ j : Fin r, s.mem (word b (base+(n+r)+j.val))=
    word b (!A.q.mask true (A.p.tag (A.q.v₁.basic j))).toNat

omit [DecidableEq E] [DecidableEq K] in
theorem projected
    (raw : Raw s t d r n maskBase basic inv (Z.data false).perm (Z.data true).perm ρ)
    (room : Space b d r n maskBase mapL mapR basic fwd inv)
    (aligned : Twin.Aligned π σ τ Bk A)
    (lab₀ : WMI.PivotCache.Labels.Image s a inv (Bk.layout false).labels)
    (lab₁ : WMI.PivotCache.Labels.Image s basic p (Bk.layout true).labels)
    (perm : Position.Forward s fwd ρ) (mask : Marks A σ s maskBase)
    (hi : endAt d r n≤e) :
    Mapped t (left A π Z) (leftSelector A π Z σ) d (bank d r n 1) (bank d r n 2) e ∧
    Mapped t (right A ρ) (fun i => (ρ i).val) (bank d r n 3) fwd (maskBase+(n+r)) e := by
  have fit := room.fit
  have lo := room.mask
  have mid := room.basis
  have dd : d≤e ∧ d≤2^b := by unfold endAt bank at fit hi;omega
  constructor
  · refine left_mapped raw.tags aligned ?_ (fun j => raw.zeros j j.isLt) ?_
      (by unfold endAt at hi;unfold bank at hi ⊢;omega)
    · intro i
      rw [raw.select]
      have lab : π ((leftTag π Z) i)=(Z.data false).perm i := π.apply_symm_apply _
      unfold leftSelector
      obtain ⟨j,hj⟩ := A.q.v₀.labels.surjective ((leftTag π Z) i)
      rw [←hj,Equiv.symm_apply_apply]
      rw [←hj] at lab
      cases j with
      | inl j =>
        rw [←show (Bk.layout false).labels (.inl j)=(Z.data false).perm i from
          (aligned.left.basic _).trans lab]
        exact lab₀.inv _
      | inr j =>
        rw [←show (Bk.layout false).labels (.inr (σ j))=(Z.data false).perm i from
          (aligned.left.free _).trans lab]
        exact lab₀.inv _
    · intro j
      rw [raw.active _ (σ j).isLt,mask.left]
  · refine right_mapped ?_ ?_ ?_ (by omega)
    · intro i
      rw [raw.right,aligned.tags,←aligned.right.basic]
      exact lab₁.fwd (.inl (ρ i))
    · intro i
      rw [raw.frame.low dd.2 _ (by have := i.isLt;omega),perm]
    · intro j
      rw [raw.frame.low dd.2 _ (by have := j.isLt;omega),mask.right]

end WMI.Search.Build.Band

import WMI.SearchClinicFlood

/-! # Target and source projections share real selector and token records -/
namespace WMI.Search.Build.Band.Clinic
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

open Machine WMI.Packed.Walk
variable {count top addr maskBase mapL mapR basic fwd inv : ℕ}
variable {keys : ℕ → ℕ}

open WMI.Search.LeafCursor
variable {G : Grid b} {ds : List ℕ} {pts : List Native.Point}

structure Material (A : Priority.Stage c F₀ F₁) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (Z : TwinDual.Layout r n) (ρ : Equiv.Perm (Fin r)) (s : State b)
    (a maskBase fwd : ℕ) : Prop where
  left : Stripe.Tape s (beginSlots a r n) (bank (beginSlots a r n) r n 1)
    (off a r n 26) (bank (beginSlots a r n) r n 2) (off a r n 99) (planes r)
    (cols r n) (Band.left A π Z).items
  right : Stripe.Tape s (bank (beginSlots a r n) r n 3) fwd
    (off a r n 27) (maskBase+(n+r)) (off a r n 99) (planes r)
    r (Band.right A ρ).items
  leftTags : SourceImage A false s (SlotsInit.index false r n) (off a r n 26)
    (off a r n 99) A.state.b₀
  rightTags : SourceImage A true s (bank (beginSlots a r n) r n 3+r) (off a r n 27)
    (off a r n 99) (rightSource π Z)

omit [DecidableEq E] [DecidableEq K] in
theorem Material.keep (Y : Material A π Z ρ s a maskBase fwd)
    (fit : off a r n 99<2^b) (tags : ∀ z, A.p.tag z<cols r n)
    (fr : ∀ z : Word b, z.val<off a r n 99 → t.mem z=s.mem z) :
    Material A π Z ρ t a maskBase fwd :=
  ⟨fun i hi => (Y.left i hi).keep le_rfl fit fr,
   fun i hi => (Y.right i hi).keep le_rfl fit fr,
   Y.leftTags.keep fit.le le_rfl (fun z => by have := tags z;unfold off;omega) fr,
   Y.rightTags.keep fit.le le_rfl (fun z => by have := tags z;unfold off;omega) fr⟩

omit [DecidableEq E] [DecidableEq K] in
theorem material
    (raw : Raw s t (beginSlots a r n) r n maskBase (SlotsInit.index true r n)
      (SlotsInit.inv false r n) (Z.data false).perm (Z.data true).perm ρ)
    (room : Space b (beginSlots a r n) r n maskBase mapL mapR (SlotsInit.index true r n)
      fwd (SlotsInit.inv false r n))
    (aligned : Twin.Aligned π σ τ Bk A)
    (lab₀ : WMI.PivotCache.Labels.Image s (SlotsInit.index false r n)
      (SlotsInit.inv false r n) (Bk.layout false).labels)
    (lab₁ : WMI.PivotCache.Labels.Image s (SlotsInit.index true r n)
      (SlotsInit.inv true r n) (Bk.layout true).labels)
    (perm : Position.Forward s fwd ρ) (mask : Marks A σ s maskBase)
    (priceL : Serials A s false (off a r n 26))
    (priceR : Serials A s true (off a r n 27)) :
    Material A π Z ρ t a maskBase fwd := by
  have width (z) : A.p.tag z<cols r n := (aligned.tags z).trans_lt (π z).isLt
  have fit := room.fit
  have lo := room.basis
  have inv := room.inverse
  have rank : r≤cols r n := by unfold WMI.PivotCache.Seed.cols;omega
  have high : endAt (beginSlots a r n) r n≤off a r n 99 := by
    unfold endAt bank beginSlots off;omega
  obtain ⟨mappedL,mappedR⟩ := projected raw room aligned lab₀ lab₁ perm mask high
  have low := raw.frame.low (by unfold endAt bank at fit;omega)
  have p₀ : Serials A t false (off a r n 26) := fun z =>
    (low _ (by have := width z;unfold beginSlots off;omega)).trans (priceL z)
  have p₁ : Serials A t true (off a r n 27) := fun z =>
    (low _ (by have := width z;unfold beginSlots off;omega)).trans (priceR z)
  have same (k z : ℕ) (lk : k≤27) (lz : z<cols r n) :
      off a r n k+z<off a r n 99 := by
    have le := Nat.mul_le_mul_right (cols r n) lk
    unfold off;omega
  have hi := high
  unfold endAt bank at hi
  unfold SlotsInit.inv at inv
  refine ⟨mappedL.tape p₀ (fun z => same _ _ (by decide) (width z))
      (by omega) (by unfold bank;omega),
    mappedR.tape p₁ (fun z => same _ _ (by decide) (width z)) (by unfold bank;omega)
      (by omega),⟨?_,p₀,by omega,fun j => same _ _ (by decide) (width _)⟩,
    ⟨?_,p₁,by unfold bank;omega,fun j => same _ _ (by decide) (width _)⟩⟩
  · intro j
    rw [low _ (by have := j.isLt;omega),aligned.tags,←A.q.grid.left,←aligned.left.basic]
    exact lab₀.fwd (.inl j)
  · intro i
    rw [raw.src,aligned.tags]
    simp only [rightSource,Equiv.trans_apply,Equiv.apply_symm_apply]

end WMI.Search.Build.Band.Clinic

import WMI.SearchBandAxes
import WMI.PivotIndexLine

/-!
# One-dimensional tag, selector and serial-price tapes

Left: selector points into the live free-slot mask padded by r leading
zeros. Right: the frozen row permutation itself is the selector.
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

def Serials (A : Priority.Stage c F₀ F₁) (s : State b) (side : Bool) (q : ℕ) :=
  ∀ z, s.mem (word b (q+A.p.tag z))=word b (Stripe.token A side z)

structure Mapped (s : State b) (X : Axis A side w) (ids : Fin w → ℕ)
    (a p h d : ℕ) : Prop where
  tags : ∀ i, s.mem (word b (a+i.val))=word b (A.p.tag (X.label i))
  select : ∀ i, s.mem (word b (p+i.val))=word b (ids i)
  low : ∀ i, h+ids i<d
  mask : ∀ i, s.mem (word b (h+ids i))=word b (X.live i).toNat

omit [DecidableEq E] [DecidableEq K] in
theorem Mapped.tape {ids : Fin w → ℕ} (read : Mapped s X ids a p h d)
    (serial : Serials A s side q) (width : ∀ z, q+A.p.tag z<d)
    (tags : a+w≤d) (select : p+w≤d) :
    Stripe.Tape s a p q h d (planes r) w X.items := by
  intro j hj
  let i : Fin w := ⟨j,hj⟩
  rw [Axis.items,dite_eq_left hj]
  refine ⟨read.tags i,⟨_,read.select i,read.low i,read.mask i⟩,
    serial _,by omega,by omega,width _,?_⟩
  dsimp only [Stripe.token]
  split <;> exact serial_small _ _

noncomputable def leftSelector (A : Priority.Stage c F₀ F₁) (π : (E ⊕ Fin r) ≃ Fin (cols r n))
    (Z : TwinDual.Layout r n) (σ : F₀ ≃ Fin (n+r)) (i : Fin (cols r n)) :=
  match A.q.v₀.labels.symm ((leftTag π Z) i) with
  | .inl j => j.val
  | .inr j => r+(σ j).val

omit [DecidableEq E] [DecidableEq K] in
theorem left_selector
    (tags : Position.Forward s a (Z.data false).perm)
    (aligned : Twin.Aligned π σ τ Bk A)
    (inv : WMI.PivotCache.Labels.Image s u g (Bk.layout false).labels)
    (i : Fin (cols r n)) :
    s.mem (word b (a+i.val))=word b (A.p.tag ((left A π Z).label i)) ∧
    s.mem (word b (g+((Z.data false).perm i).val))=word b (leftSelector A π Z σ i) := by
  have lab : π ((leftTag π Z) i)=(Z.data false).perm i := π.apply_symm_apply _
  constructor
  · rw [tags,aligned.tags,show π ((left A π Z).label i)=(Z.data false).perm i from lab]
  · unfold leftSelector
    obtain ⟨j,hj⟩ := A.q.v₀.labels.surjective ((leftTag π Z) i)
    rw [←hj,Equiv.symm_apply_apply]
    rw [←hj] at lab
    cases j with
    | inl j =>
      rw [←show (Bk.layout false).labels (.inl j)=(Z.data false).perm i from
        (aligned.left.basic _).trans lab]
      exact inv.inv _
    | inr j =>
      rw [←show (Bk.layout false).labels (.inr (σ j))=(Z.data false).perm i from
        (aligned.left.free _).trans lab]
      exact inv.inv _

omit [DecidableEq E] [DecidableEq K] in
theorem left_mapped
    (tags : Position.Forward s a (Z.data false).perm)
    (aligned : Twin.Aligned π σ τ Bk A)
    (selector : ∀ i, s.mem (word b (p+i.val))=word b (leftSelector A π Z σ i))
    (zeros : ∀ j : Fin r, s.mem (word b (h+j.val))=word b 0)
    (mask : ∀ j, s.mem (word b (h+r+(σ j).val))=
      word b (!A.q.mask false (A.p.tag (A.q.v₀.free j))).toNat)
    (low : h+cols r n≤d) :
    Mapped s (left A π Z) (leftSelector A π Z σ) a p h d := by
  refine ⟨?_,selector,?_,?_⟩
  · intro i
    rw [tags,aligned.tags,show π ((left A π Z).label i)=(Z.data false).perm i from
      π.apply_symm_apply _]
  · intro i
    unfold leftSelector
    change h+(r+(n+r))≤d at low
    split
    · rename_i j _;have := j.isLt;omega
    · rename_i j _;change h+(r+(σ j).val)<d;have := (σ j).isLt;omega
  · intro i
    change _=word b (leftFlag A ((leftTag π Z) i)).toNat
    unfold leftFlag leftSelector
    obtain ⟨j,hj⟩ := A.q.v₀.labels.surjective ((leftTag π Z) i)
    rw [←hj,Equiv.symm_apply_apply]
    cases j with
    | inl j => exact zeros j
    | inr j => rw [←Nat.add_assoc];exact mask j

omit [DecidableEq E] [DecidableEq K] in
theorem right_mapped
    (tags : ∀ i : Fin r, s.mem (word b (a+i.val))=word b (A.p.tag (A.q.v₁.basic (ρ i))))
    (perm : Position.Forward s p ρ)
    (mask : ∀ j : Fin r, s.mem (word b (h+j.val))=
      word b (!A.q.mask true (A.p.tag (A.q.v₁.basic j))).toNat)
    (low : h+r≤d) :
    Mapped s (right A ρ) (fun i => (ρ i).val) a p h d := by
  rw [A.q.grid.right] at tags mask
  exact ⟨tags,perm,fun i => by have := (ρ i).isLt;omega,fun i => mask _⟩

end WMI.Search.Build.Band

import WMI.CostReducedCarry
import WMI.CostReducedFits
import WMI.GXCompactSafety

/-! # Carrying the real original-width prices across retained digits

No full-row-rank condition on the retained pencil is used.  The
well-formedness condition mentions the digit counter even if all
actual compact matrices occupy a much smaller interval. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cost.Trace WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Cost.PriceWidth
open WMI.PivotCache.Rebase.Register
noncomputable section
variable {F : Type} [Field F] {r n d i b cut : ℕ} {a : Problem F r n}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d (i+1)} {out : WMI.Cost.Wide.Semantic.Phase m}

def Budget (m : Current a keep d i) :=
  i≤lengthBits r n d ∧ Wide.Semantic.ReducedSmall m (envelope r (lengthBits r n d-i))

theorem Budget.seed (ha : a.admissible d) : Budget (Wide.seed keep ha) := by
  refine ⟨le_rfl,?_⟩
  rw [Nat.sub_self]
  exact Wide.Semantic.seed_small ha

theorem Budget.length (H : Budget m) :
    lengthBits r n d-(i+1)+1 ≤ lengthBits r n d := by have := H.1;omega

theorem Budget.weights (m : Current a keep d (i+1)) (ha : a.admissible d)
    (j : Kept keep ⊕ Fin r) : ((Wide.next m).w j).natAbs ≤ First.top r n d := by
  rw [Wide.next_goal]
  exact (Step.signedPrefix_magnitude (Prepare.padded a d (Wide.embed keep j)) i).trans
    (Prepare.padded_bound ha.2.2.1 ha.1 _)

theorem Budget.begin (H : Budget m) (hr : 0<r) :
    Generic.Stamp (columnEquiv lab) (lengthBits r n d-(i+1)) (compactBoot (Wide.next m) lab cut) :=
  Generic.Stamp.boot compact_label_mem H.2 hr

theorem Budget.digit (H : Budget m) (ha : a.admissible d) (R : Rebase.Range r n d b) :
    DigitFits m b := by
  have wt := R.top
  have hp : 0 < First.top r n d := by unfold First.top goalBound;positivity
  have hl := (Nat.log2_lt hp.ne').mpr (show First.top r n d < 2^b by omega)
  have hi : i+1≤(First.top r n d).log2+1 := H.1
  have bits : 1<b := by
    by_contra! h
    have := Nat.pow_le_pow_right (show 0<2 by decide) h
    omega
  have hx := R.price (Nat.sub_le (lengthBits r n d) (i+1))
  refine ⟨bits,by omega,?_,?_,?_⟩
  · intro j
    have h := Budget.weights m ha j
    rw [Wide.next_goal,Function.comp_apply] at h
    unfold Signed.Fits
    omega
  · intro j
    have a := Int.natAbs_add_le (2*m.u j) 1
    rw [Int.natAbs_mul] at a
    have := (H.2 j).1
    unfold Signed.Fits
    omega
  · intro j
    have a := Int.natAbs_sub_le (2*(-m.v j)) 1
    rw [Int.natAbs_mul,Int.natAbs_neg] at a
    have := (H.2 j).2
    unfold Signed.Fits
    omega

theorem Budget.fits {m : Current a keep d i} (H : Budget m)
    (ha : a.admissible d) (R : Rebase.Range r n d b) :
    ∀ j, ∀ h : i=j+1, DigitFits (h ▸ m) b := by
  intro j h
  subst i
  exact H.digit ha R

variable [DecidableEq F]

/-- One successful epoch can absorb the unit paid by the immediately
preceding exhaustion. On the actual paired trace the tighter allowance
is restored before closing the digit, even at rank one. -/
theorem Budget.advance (H : Budget m) (hr : 0<r) {tape}
    (J : (compactBoot (Wide.next m) lab cut).Journey tape out)
    (full : out.state.deficit=0) : Budget (close m out full) := by
  have ht := Stage.boot_envelope (c:=Wide.next m) (labels:=compactLabels lab)
    compact_label_mem cut (fun j => (H.2 j).1) (fun j => (H.2 j).2)
  obtain ⟨small,_,delta⟩ := (J.envelope ht).1
  have old := H.1
  have h : out.Small (envelope r (lengthBits r n d-i)) := by
    rw [show lengthBits r n d-i=lengthBits r n d-(i+1)+1 by omega,←envelope_step]
    exact small.mono (by omega)
  obtain ⟨_,_,_,_,L,R⟩ := close_data full
  refine ⟨by omega,?_⟩
  intro j
  rw [L,R]
  exact h (.inl j)

end
end WMI.Cost.WideOuter.Reduced

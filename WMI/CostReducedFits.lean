import WMI.CostReducedSeams
import WMI.CostWideSafety

/-! Uniform original-width fits for the compact Reset and exact
physical enumeration of its permanent and temporary labels. -/
namespace WMI.Cost.WideOuter.Reduced

open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Trace WMI.Cost.Wide
open WMI.Cost.PriceWidth
noncomputable section
variable {F : Type} [Field F] {b Q r n d i : ℕ} {a : Problem F r n}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d (i+1)}

structure DigitFits (m : Current a keep d (i+1)) (b : ℕ) : Prop where
  bits : 1<b
  bit : i<b
  weight : ∀ j : Kept keep ⊕ Fin r, Signed.Fits b (Trace.goal a d i (Wide.embed keep j))
  left : ∀ j, Signed.Fits b (2*m.u j+1)
  right : ∀ j, Signed.Fits b (2*(-m.v j)-1)

theorem digit_fits (P : Program) (ℓ expo : ℕ) (ha : a.admissible d)
    (H : WMI.Cost.Wide.Semantic.ReducedSmall m (envelope r ℓ))
    (width : b=wordBits (Cold.factor P Q d expo) n)
    (hE : d+6≤expo) (hℓ : ℓ≤lengthBits r n d) (hi : i<lengthBits r n d) :
    DigitFits m b := by
  subst b
  have hn := ha.1.trans_le ha.2.1
  have drift : 2≤(d+3)*logUnit n := by
    unfold logUnit
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have wb : (d+3)*logUnit n≤wordBits (Cold.factor P Q d expo) n := by
    apply Nat.mul_le_mul_right
    have := Nat.le_max_left d expo
    unfold Cold.factor
    omega
  refine ⟨(show 1<2 by decide).trans_le (drift.trans wb),
    hi.trans_le ((lengthBits_le ha.2.1).trans wb),?_,?_,?_⟩
  · intro j
    have p := (Step.signedPrefix_magnitude (Prepare.padded a d (Wide.embed keep j)) i).trans
      ((Prepare.padded_bound ha.2.2.1 ha.1 (Wide.embed keep j)).trans (goal_poly ha.2.1 (le_refl _)))
    change Signed.Fits _ (signedPrefix _ _)
    apply Signed.fits_scratch
    have K := p.trans (Nat.pow_le_pow_right (by omega : 0<n+2) (show d+3≤expo by omega))
    omega
  · intro j
    have p := Int.natAbs_add_le (2*m.u j) 1
    rw [Int.natAbs_mul] at p
    have f := (H j).1
    exact fit_difference P Q ha.2.1 hn hℓ hE (by omega)
  · intro j
    have p := Int.natAbs_sub_le (2*(-m.v j)) 1
    rw [Int.natAbs_mul,Int.natAbs_neg] at p
    have f := (H j).2
    exact fit_difference P Q ha.2.1 hn hℓ hE (by omega)

omit [Field F] in
theorem slot_injective : Function.Injective (slot (r:=r) lab) := by
  intro x y H
  have E := Boot.idx_injective H
  have eq (z : (Kept keep ⊕ Fin r) ⊕ Fin r) :
      Sum.map (Sum.map lab id) id (Sum.map (physical lab) id z)=z := by
    rcases z with (x|x)|x <;> simp [physical]
  rw [←eq x,←eq y,E]

omit [Field F] in
theorem slot_exists {j : ℕ} (hj : j<keep.card+2*r) :
    ∃ e : (Kept keep ⊕ Fin r) ⊕ Fin r, slot lab e=j := by
  by_cases hp : j<keep.card+r
  · obtain ⟨e,he⟩ := number_exists (lab:=lab) hp
    exact ⟨.inl e,he⟩
  · have hj' : j-(keep.card+r)<r := by omega
    exact ⟨.inr ⟨_,hj'⟩,by simp only [slot,Boot.idx,Sum.map_inr,id_eq];omega⟩

def columnEquiv (lab : Fin keep.card ≃ Kept keep) :
    (Kept keep ⊕ Fin r) ≃ Fin (keep.card+r) :=
  Equiv.ofBijective (fun j => ⟨number lab j,number_lt j⟩) <| ⟨
    fun _ _ H => number_injective (congrArg Fin.val H),
    fun j => by obtain ⟨e,h⟩ := number_exists (lab:=lab) j.isLt; exact ⟨e,Fin.ext h⟩⟩

def atomEquiv (lab : Fin keep.card ≃ Kept keep) :
    ((Kept keep ⊕ Fin r) ⊕ Fin r) ≃ Fin (keep.card+2*r) :=
  Equiv.ofBijective (fun j => ⟨slot lab j,slot_lt j⟩) <| ⟨
    fun _ _ H => slot_injective (congrArg Fin.val H),
    fun j => by obtain ⟨e,h⟩ := slot_exists (lab:=lab) j.isLt; exact ⟨e,Fin.ext h⟩⟩

theorem compact_label_mem (j : Kept keep ⊕ Fin r) :
    j ∈ List.ofFn ((columnEquiv (r:=r) lab).symm) :=
  List.mem_ofFn.mpr ⟨columnEquiv lab j,(columnEquiv lab).symm_apply_apply j⟩

theorem compact_label_number :
    (List.ofFn ((columnEquiv (r:=r) lab).symm)).map (number lab)=List.range (keep.card+r) := by
  rw [List.map_ofFn]
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  rw [List.getElem_ofFn,List.getElem_range]
  exact congrArg Fin.val ((columnEquiv lab).apply_symm_apply ⟨j,by simpa using h₂⟩)

end
end WMI.Cost.WideOuter.Reduced


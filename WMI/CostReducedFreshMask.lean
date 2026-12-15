import WMI.CostReducedMarkGeneric
import WMI.PivotMarkReset

/-! Initialize the real active-slot masks at an arbitrary typed Step
boundary. Width n+r and the physical label equivalences are explicit;
a standalone full-input Solver.Phase is not assumed. -/
namespace WMI.PivotCache.Rebase.Mark.Generic
open WMI.RAM WMI.Contract WMI.Packed WMI.Search WMI.GX WMI.GX.Net.Priority WMI.PivotCache
open WMI.PivotCache.Rebase.ResetMask
noncomputable section

variable {E F : Type} [Field F] {b r n a : ℕ} {s : State b}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u : Stage c E E}
  {σ : E ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)}
  {B : Twin.Book F r n}

theorem fresh_mask (src : s.reg 100=word b (SlotsInit.index false r n))
    (rows : s.reg 102=word b r) (cols : s.reg 140=word b (n+r)) (dst : s.reg 167=word b a)
    (U : Twin.Aligned π σ σ B u)
    (L : Labels.Image s (SlotsInit.index false r n)
      (SlotsInit.inv false r n) (B.layout false).labels)
    (initial : u.q.mask = u.p.freshMask u.q.labels)
    (tags : u.NormalTags) (len : u.q.labels.length=n+r)
    (gap : SlotsInit.stop r n ≤ a) (fit : a+(n+r+r)<2^b) :
    ∃ t, Exec ResetMask.code s (ResetMask.length r (n+r)) t ∧
      Image (σ:=σ) t a u ∧ Parser.Frame s t a (n+r+r) ∧
      (∀ i : Reg, 93 ≤ i.val → t.reg i=s.reg i) := by
  have low : SlotsInit.index false r n + r + (n+r) ≤ a := by
    have hh := (SlotsInit.bounds false r n).2.trans gap
    unfold Seed.cols at hh
    omega
  obtain ⟨t,run,fr,left,right,pin⟩ := executeBoth src rows cols dst fit low
  refine ⟨t,run,⟨?_,?_⟩,fr,pin⟩
  · intro j
    have read : s.mem (word b (SlotsInit.index false r n + r + (σ j).val)) =
        word b (u.p.tag (u.q.v₀.free j)) := by
      rw [U.tags,←U.left.free,Nat.add_assoc]
      exact L.fwd (.inr (σ j))
    have bound : u.p.tag (u.q.v₀.free j) < 2^b := by
      rw [U.tags]
      have hj := (π (u.q.v₀.free j)).isLt
      unfold Seed.cols at hj
      omega
    rw [left _ (σ j).isLt,read,initial,Bin.eval,word_exact bound,word_exact (show n+r<2^b by omega)]
    simp only [freshMask,lookup_tag u.p u.q.hl,Option.map_some,Option.getD_some,active]
    cases e : u.q.v₀.free j with
    | inl x => rw [ite_eq_left (by rw [←len];exact tags.1 x)];rfl
    | inr j => rw [ite_eq_right (by rw [tags.2,len];omega)];rfl
  · intro j
    rw [right _ j.isLt,initial]
    rfl

end
end WMI.PivotCache.Rebase.Mark.Generic

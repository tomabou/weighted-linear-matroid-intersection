import WMI.PivotCrossCompactComplete
import WMI.PivotCrossSpill

/-! # The actual terminal numeric block retains the recursive controller ABI -/
namespace WMI.PivotCache.CrossBlock
open WMI.RAM WMI.Packed WMI.PivotCache.CrossSpill
variable {F : Type} [Field F] {b q rows p L dst scratch lease leased out spill k : ℕ}
  {s t : State b} {e : F ≃ Fin q} {D : Cache F rows (p*L)} {inner : Cmd}

/-- Spill is below every mutable numeric array. The numerical theorem
supplies the shown frame and pointer on its own execution; these are
then enough to return the recursive search registers alongside the
same verified score planes. -/
theorem protect_compact (ptr : s.reg 211=word b spill) (hf : spill+16≤2^b)
    (h₀ : spill+16≤dst) (h₁ : spill+16≤scratch)
    (h₂ : spill+16≤lease) (h₃ : spill+16≤out)
    (run : Exec (compactCommand e inner) (execute saveBook s) k t)
    (R : StripeResult e D t out)
    (still : t.reg 211=(execute saveBook s).reg 211)
    (fr : ∀ a : Word b, (a.val<dst ∨ dst+rows*(p*q)≤a.val) →
      (a.val<scratch ∨ scratch+q≤a.val) →
      (a.val<lease ∨ lease+leased≤a.val) →
      (a.val<out ∨ out+p*(rows*q)≤a.val) → t.mem a=(execute saveBook s).mem a)
    (text : (protect (compactCommand e inner)).span<2^b) :
    ∃ u, Exec (protect (compactCommand e inner)) s (k+72) u ∧
      RAM.run (compile (protect (compactCommand e inner))) (k+73) (word b 0) s=some u ∧
      StripeResult e D u out ∧ (∀ z∈visible, u.reg z=s.reg z) := by
  have fit : (execute saveBook s).reg 211=word b spill := by
    rw [Rows.saved (block_exec saveBook s) _ (by decide),ptr]
  obtain ⟨he,hm,ctrl⟩ := wrap ptr hf run
    (fun a _ hl => fr a (Or.inl (hl.trans_le h₀)) (Or.inl (hl.trans_le h₁))
      (Or.inl (hl.trans_le h₂)) (Or.inl (hl.trans_le h₃))) (still.trans fit)
  have exec' : Exec (protect (compactCommand e inner)) s (k+72) (execute loadBook t) := by
    rw [show k+72=36+(k+36) by omega]
    exact he
  have run' := exec'.run_compile text
  refine ⟨_,exec',by simpa [Nat.add_assoc] using run',?_,ctrl⟩
  intro i j z hz a
  unfold hit
  rw [hm]
  exact R i j z hz a

end WMI.PivotCache.CrossBlock


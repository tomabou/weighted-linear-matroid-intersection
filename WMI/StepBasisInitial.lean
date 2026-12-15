import WMI.StepBasisResident
import WMI.PivotRebaseKeys

/-! Initial and repriced records share the same native priority word.
Only that word is read, so an arbitrary edit flag and stale distances
need not be transformed before physical basis ordering. -/
namespace WMI.StepTranspose.BasisInstall
open WMI.RAM WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link WMI.PivotCache
variable {E K G₀ G₁ : Type} [Field K] [DecidableEq E] {r b n f iv a : ℕ} {s : State b}
  {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
  {z : Stage c G₀ G₁} {flag : V E r → Bool}

omit [DecidableEq E] in
theorem from_initial (ord : Edit.Aligned z.p z.q.labels) (out : Edit.Initial z s a flag)
    (P : Fin r ⊕ Fin n ≃ Fin (r+n)) (I : PivotCache.Labels.Image s f iv P)
    (side : Bool) (basis : Fin r→E⊕Fin r)
    (tags : ∀ j, z.p.tag (basis j)=(P (.inl j)).val) :
    BasisOrder.Input s f (rankBase a side) (z.p.tag ∘ basis) (z.p.t side ∘ z.p.tag ∘ basis) := by
  constructor
  · intro j
    rw [Function.comp_apply,tags]
    exact I.fwd (.inl j)
  · intro j
    let v : V E r := (side,basis j)
    let k := Edit.recordId side (z.p.tag (basis j))
    have H := out k (Edit.old z flag v)
      (by rw [List.getElem?_map,ord.exists_at z.q.hl v];rfl)
    have rank := H.2.1
    change (s.mem (word b (a+4*k+1))).val=z.p.t side (z.p.tag (basis j)) at rank
    have eq : a+4*k+1=rankBase a side+8*(z.p.tag (basis j)) := by
      unfold k Edit.recordId rankBase
      omega
    rw [eq] at rank
    exact (word_round _).symm.trans (congrArg (word b) rank)

end WMI.StepTranspose.BasisInstall

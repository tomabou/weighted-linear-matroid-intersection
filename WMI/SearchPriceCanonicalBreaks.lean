import WMI.SearchCutoffCanonical
import WMI.SearchPriceBreaks

/-! Bind the bounded-priority stage to the actual separator list and
its exclusive top rank. No assumption is needed about omitted values
or how many separator values coincide. -/
namespace WMI.Search.Build
open WMI.Search WMI.GX WMI.GX.Net
open WMI.GX.Net.Physical.Book.Link
variable {b r n : ℕ} {E K F₀ F₁ : Type} [Field K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {A : Priority.Stage c F₀ F₁} {G : Grid b}
variable {mask : V E r → Bool} {dist : V E r → ℕ}

theorem canonical_ceiling
    (len : (Cuts.entries A.p A.q.labels A.x A.y mask dist).length=2*(r+n))
    (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (j : Fin (Cuts.entries A.p A.q.labels A.x A.y mask dist).length) :
    (Cuts.record len π j).cut≤2*A.q.top+2 := by
  let order := ordered A.p A.q.labels
  have hj : j.val<order.length := by simpa only [Cuts.entries,List.length_map] using j.isLt
  let z := order[j.val]
  have raw : Rank.rawAt (Cuts.entries A.p A.q.labels A.x A.y mask dist) j=
      A.p.t z.1 (A.p.tag z.2) := by
    change ((ordered A.p A.q.labels).map (record A.p A.x A.y mask dist))[j.val].key.t=_
    rw [List.getElem_map]
    rfl
  have bp := A.bound z.1 z.2
  change 2*Rank.rawAt _ j+1≤_
  rw [raw]
  omega

theorem canonical_breaks
    (len : (Cuts.entries A.p A.q.labels A.x A.y mask dist).length=2*(r+n))
    (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    {xs : List Cuts.Key}
    (count : (Cuts.selected r xs).length=r*2)
    (ord : (Cuts.cuts r xs).Pairwise (·≤·))
    (image : G.cut=fun i => ((Cuts.cuts r xs)[i]?).getD (2*A.q.top+2))
    (size : G.height=Cuts.height r)
    (prov : ∀ a∈xs, ∃ j, a=Cuts.record len π j) :
    Breaks G (Cuts.cuts r xs) (2*A.q.top+2) :=
  Breaks.fromRank len π count ord image size prov (canonical_ceiling len π)

end WMI.Search.Build

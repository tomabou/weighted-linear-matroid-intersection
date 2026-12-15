import WMI.SearchCutoffFull
import WMI.SearchTreeBreaks

/-! The actual physical directory is globally monotone, since all
unallocated indices use the same exclusive top rank. -/
namespace WMI.Search.Build
variable {b top : ℕ} {G : Grid b} {ds : List ℕ}

theorem Breaks.mono (h : Breaks G ds top) : Monotone G.cut := by
  intro i j ij
  by_cases close : j≤2^G.height
  · exact h.increasing i j ij close
  · have hj : ds.length≤j := h.length.le.trans (Nat.le_of_lt (Nat.lt_of_not_ge close))
    have atJ : G.cut j=top := by simp only [h.index,List.getElem?_eq_none hj];rfl
    rw [atJ]
    by_cases inside : i<2^G.height
    · rw [h.at_index inside]
      exact h.ceiling _ (List.getElem_mem _)
    · have hi : ds.length ≤ i := h.length.le.trans (Nat.le_of_not_gt inside)
      simp only [h.index,List.getElem?_eq_none hi]
      exact le_rfl

variable {r n : ℕ} {entries : List WMI.Adjust.Entry}

theorem Breaks.fromRank {xs : List Cuts.Key}
    (len : entries.length=2*(r+n)) (π : Bool → Fin r ⊕ Fin n ≃ Fin (r+n))
    (exactCount : (Cuts.selected r xs).length=r*2)
    (ord : (Cuts.cuts r xs).Pairwise (·≤·))
    (image : G.cut=fun i => ((Cuts.cuts r xs)[i]?).getD top)
    (size : G.height=Cuts.height r)
    (provenance : ∀ a∈xs, ∃ j : Fin entries.length, a=Cuts.record len π j)
    (ceil : ∀ j : Fin entries.length, (Cuts.record len π j).cut≤top) :
    Breaks G (Cuts.cuts r xs) top := by
  refine ⟨(Cuts.length exactCount).trans ?_,ord,image,?_⟩
  · rw [size]
    rfl
  · intro u hu
    rw [Cuts.cuts,List.mem_append] at hu
    rcases hu with pad|key
    · rw [(List.mem_replicate.mp pad).2]
      exact Nat.zero_le _
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp key
      obtain ⟨j,rfl⟩ := provenance a (List.mem_filter.mp ha).1
      exact ceil j

theorem Breaks.first_zero {xs : List Cuts.Key}
    (H : Breaks G (Cuts.cuts r xs) top) : G.cut 0=0 := by
  have nonempty : 0<Cuts.count r := by
    have := Cuts.enough r
    unfold Cuts.count
    omega
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt nonempty) with ⟨c,hc⟩
  rw [H.index,Cuts.cuts,hc,List.replicate_succ]
  rfl

end WMI.Search.Build

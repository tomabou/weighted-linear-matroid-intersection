import WMI.GXPreflightArchive
import WMI.SearchPriceCanonicalBreaks

/-! The logical view of the actual cutoff tape is already determined
by the preflight input. Sortedness, leading padding, and the exclusive
top can be proved directly and do not require an executed future cap. -/
namespace WMI.PivotCache.Rebase.Register.Preflight
open WMI.Search WMI.Search.Build WMI.GX WMI.GX.Net WMI.GX.Net.Priority
variable {F E : Type} [Field F] {r n : ℕ} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
variable {u : Stage c E E} {B : WMI.PivotCache.Twin.Book F r n}
variable {f : V E r → Bool} {h : u.q.labels.length=n+r}

theorem canonical_length : (canonical u B f h).length=Cuts.total r := by
  let len := Cuts.entries_length u.p _ u.x u.y f (fun _=>0) h
  let π := fun x => (B.layout x).labels
  have k := Cuts.exact_size (Cuts.rec_injective len π) (Cuts.rec_cover len π)
  unfold canonical Cuts.canonicalCuts
  rw [List.length_append,List.length_replicate,List.length_mergeSort,k,Cuts.count]
  have := Cuts.enough r
  omega

theorem canonical_ordered : (canonical u B f h).Pairwise (·≤·) := by
  unfold canonical Cuts.canonicalCuts
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate_of_refl, List.pairwise_mergeSort' (fun a b:ℕ=>a≤b) _,?_⟩
  intro a ha b _
  rw [(List.mem_replicate.mp ha).2]
  exact Nat.zero_le _

theorem canonical_bounded {x : ℕ} (mem : x∈canonical u B f h) : x≤2*u.q.top+2 := by
  unfold canonical Cuts.canonicalCuts at mem
  rcases List.mem_append.mp mem with h₀|h₁
  · rw [(List.mem_replicate.mp h₀).2]
    exact Nat.zero_le _
  · have hm := (List.mergeSort_perm _ _).mem_iff.mp h₁
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp ha).1
    exact canonical_ceiling (A:=u) _ _ j

theorem cutAt_monotone : Monotone (cutAt u B f h) := by
  let xs := canonical u B f h
  intro i j le
  by_cases hj : j<xs.length
  · have hi := lt_of_le_of_lt le hj
    change xs[i]?.getD (2*u.q.top+2)≤xs[j]?.getD (2*u.q.top+2)
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,Option.getD_some]
    rcases lt_or_eq_of_le le with lt|rfl
    · exact List.pairwise_iff_getElem.mp canonical_ordered _ _ _ _ lt
    · exact le_rfl
  · change xs[i]?.getD (2*u.q.top+2)≤xs[j]?.getD (2*u.q.top+2)
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hj),Option.getD_none]
    by_cases hi : i<xs.length
    · rw [List.getElem?_eq_getElem hi,Option.getD_some]
      exact canonical_bounded (List.getElem_mem _)
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]

theorem cutAt_zero : cutAt u B f h 0=0 := by
  have P : 0<Cuts.count r := by
    have := Cuts.enough r
    unfold Cuts.count
    omega
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero P.ne'
  unfold cutAt canonical Cuts.canonicalCuts
  rw [e,List.replicate_succ]
  rfl

theorem cutAt_exclusive : cutAt u B f h (2^Cuts.height r)=2*u.q.top+2 := by
  rw [cutAt,List.getElem?_eq_none]
  · rfl
  · rw [canonical_length]
    rfl

theorem cutAt_spec :
    Monotone (cutAt u B f h) ∧ cutAt u B f h 0=0 ∧ 2*u.q.top+1<cutAt u B f h (2^Cuts.height r) := by
  refine ⟨cutAt_monotone,cutAt_zero,?_⟩
  rw [cutAt_exclusive]
  omega

end WMI.PivotCache.Rebase.Register.Preflight

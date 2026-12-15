import WMI.SearchCutoffCanonical
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange

/-! Canonical cut vector used only in the correctness statement for
dynamic retries. The RAM still sorts and selects the actual records
once per real attempt. Equal-priority records may be permuted without
changing the cut vector, including repeated cut values. -/
namespace WMI.Search.Cuts

def canonicalCuts (r : ℕ) (xs : List Key) :=
  List.replicate (count r) 0 ++ (selected r xs).mergeSort (fun a b => decide (a≤b))

theorem selected_perm {r : ℕ} {xs ys : List Key} (h : xs.Perm ys) :
    (selected r xs).Perm (selected r ys) := by
  exact (h.filter (fun a : Key=>decide (a.slot<r))).map Key.cut

theorem canonical_eq {r : ℕ} {xs ys : List Key} (perm : xs.Perm ys)
    (ordered : (Cuts.cuts r xs).Pairwise (·≤·)) :
    Cuts.cuts r xs=canonicalCuts r ys := by
  have h₀ : (selected r xs).Pairwise (·≤·) :=
    ordered.sublist (List.sublist_append_right _ _)
  have h₁ : ((selected r ys).mergeSort (fun a b => decide (a≤b))).Pairwise (·≤·) :=
    List.pairwise_mergeSort' (fun a b : ℕ=>a≤b) _
  have pr := (selected_perm (r:=r) perm).trans (List.mergeSort_perm (selected r ys) (fun a b : ℕ=>decide (a≤b))).symm
  have E := List.Perm.eq_of_pairwise' h₀ h₁ pr
  exact congrArg (List.append (List.replicate (count r) 0)) E

theorem canonical_perm {r n : ℕ} {s : List WMI.Adjust.Entry}
    (hn : s.length=2*(r+n)) (π : Bool→Fin r ⊕ Fin n ≃ Fin (r+n))
    (σ : Equiv.Perm (Fin s.length)) :
    (List.ofFn (record hn π ∘ σ)).Perm (List.ofFn (record hn π)) :=
  σ.ofFn_comp_perm _

end WMI.Search.Cuts


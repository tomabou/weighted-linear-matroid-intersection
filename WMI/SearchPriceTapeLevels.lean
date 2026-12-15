import WMI.SearchPriceRouting

/-! Exact association of the non-numerical crossing packet charge with
the same per-depth native call lists as the matrix fee. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Nested.Dispatch
open Finset
variable {b : ℕ}

theorem tape_mass_levels (caps : Budget) (G : Grid b) (h j p : ℕ) (f : Frozen) (xs : List Token) :
    tapeMass caps (plan G h j p) f xs =
    ∑ d∈range h, ((callsAt caps (plan G h j p) f xs d).map (fun x => x.stream.length)).sum := by
  induction h generalizing j p f xs with
  | zero => simp [plan,tapeMass]
  | succ h ih =>
    rw [Finset.sum_range_succ']
    simp only [plan,tapeMass,callsAt,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [sum_add_distrib,ih,ih]
    omega

theorem root_short (ss : List Seed) :
    (Nested.roots ss).length≤2*(Nested.roots ss).countP own+1 := by
  have eq : (Nested.roots ss).countP own=ss.length := by
    induction ss with
    | nil => rfl
    | cons x xs ih =>
      cases x
      simp [Nested.roots,own,List.countP_cons] at ih ⊢
      omega
  rw [eq,Nested.roots_length]
  omega

end WMI.Search.Build

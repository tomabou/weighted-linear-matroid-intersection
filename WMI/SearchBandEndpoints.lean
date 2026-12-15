import WMI.SearchBandOrder

/-!
# Endpoints are common to every node on the same separator

The first slot of rank strictly less than k is a monotone split point,
even after deleting arbitrary targets. Empty intervals retain sentinel
endpoints, so summing physical spans also accounts for all holes.
-/
namespace WMI.Search.Build.Band
open WMI.RAM WMI.Search.Cut WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {b r n H k l x j : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}
open WMI.Search.Splice WMI.GX.Net.Lane WMI.PivotCache WMI.PivotCache.Seed
variable {side : Bool} {C : Slots b} {π : (E ⊕ Fin r) ≃ Fin (cols r n)}
variable {Z : TwinDual.Layout r n} {ρ : Equiv.Perm (Fin r)}
open WMI.GX.Net.Priority.Stage
variable {pos : Node → ℕ} {w : ℕ} {v₀ v₁ : Node}

def witness (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ)
    (pos : Node → ℕ) (k i : ℕ) :=
  i=w ∨ ∃ x : Node, Stripe.Eligible A side x ∧ A.q.graph.rank x<k ∧ i=pos x

theorem exists_cut (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ)
    (pos : Node → ℕ) (k : ℕ) : ∃ i, witness A side w pos k i :=
  ⟨w,Or.inl rfl⟩

noncomputable def first (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ)
    (pos : Node → ℕ) (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_cut A side w pos k)

theorem first_spec : witness A side w pos k (first A side w pos k) := by
  classical
  exact Nat.find_spec (exists_cut A side w pos k)

theorem first_low (h : witness A side w pos k j) : first A side w pos k ≤ j := by
  classical
  exact Nat.find_min' (exists_cut A side w pos k) h

theorem first_le : first A side w pos k ≤ w := first_low (.inl rfl)

theorem first_anti (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ) (pos : Node → ℕ) :
    Antitone (first A side w pos) := by
  intro l k le
  apply first_low
  rcases first_spec (A:=A) (side:=side) (w:=w) (pos:=pos) (k:=l) with he|⟨v,a,b,c⟩
  · exact .inl he
  · exact .inr ⟨v,a,b.trans_le le,c⟩

noncomputable def extent (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ)
    (pos : Node → ℕ) (k : ℕ) := w-first A side w pos k

theorem extent_mono (A : Priority.Stage c F₀ F₁) (side : Bool) (w : ℕ) (pos : Node → ℕ) :
    Monotone (extent A side w pos) := by
  intro l k le
  exact Nat.sub_le_sub_left (first_anti A side w pos le) w

theorem span_eq :
    extent A side w pos k - extent A side w pos l =
    first A side w pos l - first A side w pos k := by
  have l₁ := first_le (A:=A) (side:=side) (w:=w) (pos:=pos) (k:=k)
  have l₂ := first_le (A:=A) (side:=side) (w:=w) (pos:=pos) (k:=l)
  unfold extent;omega

theorem Ascending.top (inc : Ascending A side w pos) (h : Stripe.Eligible A side v₀) :
    A.q.graph.rank v₀ < k ↔ first A side w pos k ≤ pos v₀ := by
  constructor
  · exact fun lt => first_low (.inr ⟨_,h,lt,rfl⟩)
  · intro le
    rcases first_spec (A:=A) (side:=side) (w:=w) (pos:=pos) (k:=k) with eq|⟨v,hv,lt,eq⟩
    · have := inc.range _ h;omega
    by_contra fail
    have hi : A.q.graph.rank v<A.q.graph.rank v₀ := by omega
    have order : A.p.ordered v₀ v=true := by
      unfold Priority.ordered
      rw [decide_eq_true_eq]; exact Or.inl hi
    have ne : v₀≠v := by rintro rfl;omega
    have := inc.sorted _ _ h hv order ne
    omega

theorem Ascending.interval (inc : Ascending A side w pos) (v : Node) :
    v∈targets A side l k ↔ Stripe.Eligible A side v ∧
      first A side w pos k ≤ pos v ∧ pos v < first A side w pos l := by
  rw [target_mem]
  refine and_congr_right fun hv => ?_
  have u := inc.top (k:=k) hv
  have z := inc.top (k:=l) hv
  omega

end WMI.Search.Build.Band

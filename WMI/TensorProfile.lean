import WMI.TensorPrune
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Specification of an ordered greedy tensor profile, independent of
the algorithm used for its rank tests. -/
namespace WMI.TensorPrune

open scoped Classical

variable {K E : Type} [Field K] [DecidableEq E] {r : ℕ}

noncomputable def select (v : E → Fin r × Fin r → K) :
    List E → Finset E → Finset E
  | [], S => S
  | a::xs, S =>
    if v a ∈ Submodule.span K (v '' (S : Set E)) then select v xs S
    else select v xs (insert a S)

theorem select_mono (v : E → Fin r × Fin r → K) (xs : List E) (S : Finset E) :
    S ⊆ select v xs S := by
  induction xs generalizing S with
  | nil => exact fun _ hx => hx
  | cons a xs ih =>
    rw [select]
    split
    · exact ih S
    · exact Finset.Subset.trans (Finset.subset_insert _ _) (ih _)

theorem select_indep (v : E → Fin r × Fin r → K) (xs : List E) (S : Finset E)
    (h : LinearIndepOn K v (S : Set E)) : LinearIndepOn K v (select v xs S : Set E) := by
  induction xs generalizing S with
  | nil => exact h
  | cons a xs ih =>
    rw [select]
    split
    · exact ih S h
    · rename_i hn
      apply ih
      rw [Finset.coe_insert]
      have ha : a ∉ (S : Set E) := fun hm => hn (Submodule.subset_span ⟨a, hm, rfl⟩)
      exact (linearIndepOn_insert ha).2 ⟨h, hn⟩

theorem select_covers (v : E → Fin r × Fin r → K) (w : E → Int) (xs : List E)
    (S : Finset E)
    (hsorted : xs.Pairwise fun a b => w b ≤ w a)
    (hstart : ∀ a ∈ xs, ∀ b ∈ S, w a ≤ w b)
    (a : E) (ha : a ∈ xs) :
    v a ∈ Submodule.span K (v '' {b | b ∈ select v xs S ∧ w a ≤ w b}) := by
  induction xs generalizing S with
  | nil => simp at ha
  | cons hd xs ih =>
    have ht := List.pairwise_cons.mp hsorted
    rw [select]
    split
    · rename_i hspan
      rcases List.mem_cons.mp ha with he | he
      · subst hd
        apply Submodule.span_mono _ hspan
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z, ⟨select_mono v xs S hz, hstart a (by simp) z hz⟩, rfl⟩
      · exact ih S ht.2 (fun z hz => hstart z (List.mem_cons_of_mem _ hz)) he
    · rcases List.mem_cons.mp ha with he | he
      · subst hd
        exact Submodule.subset_span ⟨a, ⟨select_mono v xs _ (Finset.mem_insert_self _ _), le_rfl⟩, rfl⟩
      · apply ih (insert hd S) ht.2 _ he
        intro z hz b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ht.1 z hz
        · exact hstart z (List.mem_cons_of_mem _ hz) b hb

theorem select_profile (A B : Matrix (Fin r) E K) (w : E → Int) (xs : List E)
    (hsorted : xs.Pairwise fun a b => w b ≤ w a) (hall : ∀ e, e ∈ xs) :
    ReplacementProfile A B w (select (productColumn A B) xs ∅) :=
  fun e _ => select_covers _ w xs ∅ hsorted (by simp) e (hall e)

theorem select_card (v : E → Fin r × Fin r → K) (xs : List E) :
    (select v xs ∅).card ≤ r ^ 2 := by
  have hempty : LinearIndepOn K v (↑(∅ : Finset E) : Set E) := by simp
  have hi := select_indep v xs ∅ hempty
  have hb := LinearIndependent.fintype_card_le_finrank hi
  simpa [Module.finrank_fintype_fun_eq_card, pow_two] using hb

end WMI.TensorPrune

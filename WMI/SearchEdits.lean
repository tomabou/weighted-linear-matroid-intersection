import WMI.SearchReturns
import WMI.GXComplete

/-!
# Pair prices at the end of the failed edits

Return membership suffices because each actual return occurs once. The two
returns of a paired arc occur together, preserving the sum. A free pair
without a zero-length arc may lose one unit on the left: integer slack
pays for it. Singletons retain their phase prices. Dominance follows
from validity of the post-edit grids with their label views.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}

variable [DecidableEq E]

def editedLeft (p : Priority E r) (s : c.At) (events : List Event) (x : Labels E r) :
    Labels E r
  | .inr k => x (.inr k)
  | .inl e => if Event.ret (p.node s (false,.inl e)) ∈ events then x (.inl e) - 1
              else x (.inl e)

def editedRight (p : Priority E r) (s : c.At) (events : List Event) (y : Labels E r) :
    Labels E r
  | .inr k => y (.inr k)
  | .inl e => if Event.ret (p.node s (true,.inl e)) ∈ events then y (.inl e) + 1
              else y (.inl e)

variable [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem mate_back {e : E} (h : matched s e) :
    (freeze hp ht hl mask cut).mate true (p.tag (.inl e)) = true :=
  (adj_iff hp ht hl mask cut).mpr ⟨_,.back e h,rfl,
    by simp [Net.back,node,h],by simp [Net.back,node,h]⟩

theorem mate_forward {e : E} (h : ¬matched s e)
    (eligible : x (.inl e) + y (.inl e) = c.w e - 1) :
    (freeze hp ht hl mask cut).mate false (p.tag (.inl e)) = true :=
  (adj_iff hp ht hl mask cut).mpr ⟨_,.forward e h,by simp only [Net.forward]; omega,
    by simp [Net.forward,node,h],by simp [Net.forward,node,h]⟩

variable {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))
variable {v₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ : Layout (E ⊕ Fin r) F₁ K r}
variable {d₀ : Table (Fin r) F₀ K} {d₁ : Table F₁ (Fin r) K}

include hr result

theorem edited_paired {e : E} (h : matched s e) :
    editedLeft p s events x (.inl e) + editedRight p s events y (.inl e) = c.w e := by
  have eq := doubling_pop_iff hp ht hl mask cut hr result (mate_back hp ht hl mask cut h)
  obtain ⟨i,hi⟩ := h
  have he := hp.matched i e hi
  simp only [Bool.not_true] at eq
  simp only [editedLeft,editedRight,node,ite_eq_left (show matched s e from ⟨i,hi⟩),eq]
  split <;> omega

theorem edited_free {e : E} (h : ¬matched s e)
    (eligible : x (.inl e) + y (.inl e) = c.w e - 1) :
    editedLeft p s events x (.inl e) + editedRight p s events y (.inl e) = c.w e - 1 := by
  have eq := doubling_pop_iff hp ht hl mask cut hr result
    (mate_forward hp ht hl mask cut h eligible)
  simp only [Bool.not_false] at eq
  simp only [editedLeft,editedRight,node,ite_eq_right h,eq]
  split <;> omega

theorem edited_lower (e : E) :
    c.w e - 1 ≤ editedLeft p s events x (.inl e) + editedRight p s events y (.inl e) := by
  by_cases h : matched s e
  · rw [edited_paired hp ht hl mask cut hr result h]; omega
  by_cases elig : x (.inl e) + y (.inl e) = c.w e - 1
  · exact (edited_free hp ht hl mask cut hr result h elig).ge
  have := hp.lower e
  simp only [editedLeft,editedRight]
  split <;> split <;> omega

theorem doubling_edited
    (g' : AtGrids s (editedLeft p s events x) (editedRight p s events y) v₀ v₁ d₀ d₁)
    (hd₀ : d₀.Valid) (hd₁ : d₁.Valid) :
    Prices c s (editedLeft p s events x) (editedRight p s events y) Δ := by
  have h₀ : v₀.Represents (copyCols D₀ c.q) := by
    rw [Layout.Represents,g'.left,g'.mat₀]
    exact s.left
  have h₁ : v₁.Represents (copyCols D₁ (c.q ∘ c.π)) := by
    rw [Layout.Represents,g'.right,g'.mat₁]
    exact s.right
  refine ⟨?_,?_,edited_lower hp ht hl mask cut hr result,
    fun i e hi => edited_paired hp ht hl mask cut hr result ⟨i,hi⟩,hp.roots,hp.terminals⟩
  · have h := Layout.left_live h₀ g'.slot₀ hd₀ g'.key₀ g'.free₀
    rw [g'.left,g'.mat₀] at h
    exact h
  · have h := Layout.right_live h₁ g'.slot₁ hd₁ g'.key₁ g'.free₁
    rw [g'.right,g'.mat₁] at h
    exact h

end WMI.GX.Net.Priority

import WMI.GXAtlasRun
import WMI.GXDictStage

/-!
# Recovering the logical directory from the physical coordinate image

The four lists below are views of one permutation on each side.
Their concatenation need not be in tag order; the sweeps scatter into
that order by construction. Start and terminal bits use the **current**
bases, not the initial singleton inventory.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Atlas
open WMI.RAM WMI.GX.Net.Priority Lane.Stream

variable {E K : Type} {r b p : ℕ} {g : Book E K r b}
variable {P : Priority E r} {s : State b} {a : Bank} {v : V E r}

def tags (g : Book E K r b) (P : Priority E r) (a : Bank) :=
  (g.group a).map fun v => P.tag v.2

theorem tag_length (g : Book E K r b) (P : Priority E r) (a : Bank) :
    (tags g P a).length = extent g.labels.length r a := by rw [tags,List.length_map,g.group_size]

theorem tag_bound (valid : ∀ z, P.tag z < g.labels.length+r) :
    ∀ a j, j ∈ tags g P a → j < g.labels.length+r := by
  intro a j hj
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hj
  exact valid _

theorem tag_nodup (g : Book E K r b) (P : Priority E r) (a : Bank) :
    (tags g P a).Nodup := by
  unfold tags group
  split
  · rw [List.map_map]
    exact g.unique.map (fun _ _ h => Sum.inr.inj ((g.side _).labels.injective (P.inj h)))
  · rw [List.map_map]
    exact (List.nodup_finRange _).map
      (fun _ _ h => Sum.inl.inj ((g.side _).labels.injective (P.inj h)))

theorem tag_side (h : v ∈ g.group a) : v.1 = a.1 := by
  unfold group at h
  split at h <;> obtain ⟨j,_,rfl⟩ := List.mem_map.mp h <;> rfl

variable [DecidableEq E]

theorem tag_position (h : v ∈ g.group a) : (g.pos v).1 = a := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
  rw [←eq,g.lookup]

theorem tag_apart (g : Book E K r b) (P : Priority E r) :
    ∀ a c, a ≠ c → a.1 = c.1 → ∀ j ∈ tags g P a, j ∉ tags g P c := by
  intro a c ne he j hj hk
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hk
  have heq : v = u := Prod.ext ((tag_side hv).trans (he.symm.trans (tag_side hu).symm)) (P.inj eq)
  subst v
  exact ne ((tag_position hu).symm.trans (tag_position hv))

theorem live (image : Filled s (tags g P) p g.labels.length (Lane.planes r) g.space.dist)
    (v : V E r) :
    Mark s p g.labels.length (g.space.dist (g.pos v).1) (Lane.planes r) (g.pos v).1
      (g.pos v).2 (P.tag v.2) := by
  have e : (tags g P (g.pos v).1)[(g.pos v).2]? = some (P.tag v.2) := by
    rw [tags,List.getElem?_map,g.value];rfl
  simpa only [Nat.zero_add] using (image _).entry _ _ e

theorem pos_side (g : Book E K r b) (v : V E r) : (g.pos v).1.1 = v.1 := by
  exact (tag_side (List.mem_of_getElem? (g.value v))).symm

theorem basic_iff (g : Book E K r b) (v : V E r) :
    (g.pos v).1.2 = false ↔ ∃ i, (g.side v.1).basic i = v.2 := by
  rcases v with ⟨a,l⟩
  obtain ⟨i|j,rfl⟩ := (g.side a).labels.surjective l
  · change (g.pos (a,(g.side a).basic i)).1.2 = false ↔ ∃ i', (g.side a).basic i' = _
    rw [g.basic]
    exact iff_of_true rfl ⟨i,rfl⟩
  · change (g.pos (a,(g.side a).free j)).1.2 = false ↔ ∃ i, (g.side a).basic i = _
    rw [g.free]
    exact iff_of_false (by simp) (by rintro ⟨i,h⟩;exact (g.side a).disjoint i j h)

end WMI.GX.Net.Physical.Book.Link.Build.Atlas

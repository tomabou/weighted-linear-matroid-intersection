import WMI.GXPlateSlots

/-!
# Every physical mate descriptor denotes the correct singleton or ordinary arc
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate.Pair
open WMI.RAM Rank Ink WMI.GX.Net.Priority WMI.Search
variable {E K : Type} [Field K] [DecidableEq E] {r b q D a p msk z w j x t : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s : State b} {F : Bool → ℕ} {side : Bool}
variable {es : List Event} {f : V E r → Bool}
variable {nd : u.q.labels.Nodup} {space : Space u.q.labels.length r b}
variable {v : V E r}

theorem ordinary {l : E} (norm : u.NormalTags)
    (result : Row layout s p (Printed u nd space es side j))
    (get : ((u.book nd space).group (target side))[j]? = some (side,.inl l))
    (matchFlag : side = decide (matched u.state l)) :
    Desc.Card (u.book nd space) u.state (costAt u es false) (costAt u es true)
      s p (target side) (side,.inl l) := by
  have tag : tagAt (u.book nd space) u.p (target side) j = u.p.tag (.inl l) := by
    rw [tagAt,Atlas.tags,List.getElem?_map,get];rfl
  obtain ⟨t,⟨flag,live⟩,wordEq⟩ := result
  have h : 1 < 2^b := by have := space.positive;have := Nat.lt_two_pow_self (n:=b);omega
  refine .pair ?_ matchFlag (decode ⟨t,live l tag,wordEq⟩)
  rw [wordEq 0 43 rfl,flag,tag,decide_eq_true (norm.1 l)]
  exact nonzero h Nat.one_pos

theorem singleton {l : Fin r} (norm : u.NormalTags)
    (result : Row layout s p (Printed u nd space es side j))
    (get : ((u.book nd space).group (target side))[j]? = some (side,.inr l))
    (stop : Desc.Isolated u.state (side,.inr l)) :
    Desc.Card (u.book nd space) u.state (costAt u es false) (costAt u es true)
      s p (target side) (side,.inr l) := by
  have tag : tagAt (u.book nd space) u.p (target side) j = u.p.tag (.inr l) := by
    rw [tagAt,Atlas.tags,List.getElem?_map,get];rfl
  obtain ⟨t,⟨flag,_⟩,wordEq⟩ := result
  refine .dead ?_ stop
  rw [wordEq 0 43 rfl,flag,tag,norm.2,decide_eq_false (Nat.not_lt.mpr (Nat.le_add_right _ _))]
  rfl

theorem cards (norm : u.NormalTags)
    (rows : Records layout s p (extent u.q.labels.length r (target side))
      (Printed u nd space es side))
    (get : ((u.book nd space).group (target side))[j]? = some v) :
    Desc.Card (u.book nd space) u.state (costAt u es false) (costAt u es true)
      s (p+10*j) (target side) v := by
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rw [group_size] at lt
  have row := rows j lt
  cases side
  · have lt' : j < u.q.labels.length := lt
    have item : (false,u.q.v₀.free u.q.labels[j]) = v := by
      change (u.q.labels.map fun l => (false,u.q.v₀.free l))[j]? = _ at get
      rw [List.getElem?_map,List.getElem?_eq_getElem lt'] at get
      exact Option.some.inj get
    subst v
    cases lab : u.q.v₀.free u.q.labels[j] with
    | inl l =>
      rw [lab] at get
      exact ordinary norm row get (decide_eq_false (unmatched₀ u.q.grid.left lab)).symm
    | inr l =>
      rw [lab] at get
      refine singleton norm row get ⟨l,.inr ⟨rfl,?_⟩⟩
      rintro ⟨i,hi⟩
      exact u.q.v₀.disjoint i _ ((congrFun u.q.grid.left _).trans (hi.trans lab.symm))
  · have lt' : j < r := lt
    let i : Fin r := ⟨j,lt'⟩
    have item : (true,u.state.b₁ i) = v := by
      change ((List.finRange r).map fun l => (true,u.q.v₁.basic l))[j]? = _ at get
      rw [List.getElem?_map,List.getElem?_eq_getElem (by simp [lt']),List.getElem_finRange,
        u.q.grid.right] at get
      exact Option.some.inj get
    subst v
    cases lab : u.state.b₁ i with
    | inl l =>
      rw [lab] at get
      exact ordinary norm row get (decide_eq_true (matched_right lab)).symm
    | inr l =>
      rw [lab] at get
      exact singleton norm row get ⟨l,.inl rfl⟩

end WMI.GX.Net.Physical.Book.Link.Build.Plate.Pair

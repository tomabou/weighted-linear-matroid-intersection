import WMI.SearchCutoffSilent
import WMI.GXEditIndex

/-! Physical record index 2*tag+side from the live order determines
both tier and tag. This closes the correspondence needed by the
separator proof; no priority value is supplied by a serialized tree. -/
namespace WMI.Search.Cuts
open WMI.GX WMI.GX.Net
open WMI.GX.Net.Physical.Book.Link
variable {E K : Type} [Field K] {r n : ℕ} {A B : Matrix (Fin r) E K}
variable {c : Scale A B} {s : c.At} {x y : Labels E r} {p : Priority E r}
variable {ls : List E} {flag : V E r → Bool} {dist : V E r → ℕ}

def entries (p : Priority E r) (ls : List E) (x y : Labels E r)
    (flag : V E r → Bool) (dist : V E r → ℕ) :=
  (WMI.GX.Net.Physical.Book.Link.ordered p ls).map (WMI.GX.Net.Physical.Book.Link.record p x y flag dist)

theorem entries_length (p : Priority E r) (ls : List E) (x y : Labels E r)
    (flag : V E r → Bool) (dist : V E r → ℕ) (h : ls.length=n) :
    (entries p ls x y flag dist).length=2*(r+n) := by
  unfold entries
  rw [List.length_map,WMI.GX.Net.Physical.Book.Link.size,h,Nat.add_comm n r]

theorem canonical_tier (aligned : Edit.Aligned p ls)
    (len : (entries p ls x y flag dist).length=2*(r+n))
    (j : Fin (entries p ls x y flag dist).length) :
    Rank.rawAt (entries p ls x y flag dist) j=p.t (Cuts.side j) (permanent len j).val := by
  have h : j.val<(WMI.GX.Net.Physical.Book.Link.ordered p ls).length := by
    have := j.isLt
    simpa only [entries,List.length_map] using this
  let z := (WMI.GX.Net.Physical.Book.Link.ordered p ls)[j.val]
  have atZ : (WMI.GX.Net.Physical.Book.Link.ordered p ls)[j.val]?=some z := List.getElem?_eq_getElem h
  have index := aligned.loc atZ
  change 2*p.tag z.2+z.1.toNat=j.val at index
  have bit := side_value j
  have sideId : Cuts.side j=z.1 := by
    cases h₁ : z.1 <;> cases h₂ : Cuts.side j <;> simp [h₁,h₂] at bit index ⊢ <;> omega
  have tagId : (permanent len j).val=p.tag z.2 := by
    change j.val/2=p.tag z.2
    have hi : z.1.toNat<2 := by cases z.1 <;> decide
    omega
  rw [sideId,tagId]
  change ((WMI.GX.Net.Physical.Book.Link.ordered p ls).map
    (WMI.GX.Net.Physical.Book.Link.record p x y flag dist))[j.val].key.t=_
  rw [List.getElem_map]
  rfl

end WMI.Search.Cuts

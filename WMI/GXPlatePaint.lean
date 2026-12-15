import WMI.GXPlateInput

/-!
# End-to-end construction of a side's target serial and eligibility planes

Both the price words and the membership tests come from the edited
tape and the two original slot maps. We retain the same lookup table
in registers for constructing the source descriptors.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate
open WMI.RAM WMI.Contract WMI.Cost.Trace WMI.GX.Net.Priority Lane
open Ink WMI.Search

variable {E K : Type} [Field K] [DecidableEq E] {r b q D a p msk z w j x : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s : State b} {F : Bool → ℕ} {side : Bool}
variable {t : State b}
variable {es : List Event} {f : V E r → Bool}
variable {nd : u.q.labels.Nodup} {space : Space u.q.labels.length r b}

def Painted (u : Stage c E E) (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b)
    (es : List Event) (side : Bool) (t : State b) (p : ℕ) :=
  let book := u.book nd space
  let X := costAt u es side
  let tags := tagAt book u.p (target side)
  ∀ j < extent u.q.labels.length r (target side),
    Charged book (target side) t p j
      (serial (X ∘ rowTag u side)
        (price (!side) u.q.labels.length (tags j) (valueAt book X (target side) j)))
      (active (!side) u.q.labels.length (tags j))

theorem Base.paint (R : Base u s a D es f F) (side : Bool)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b)
    (width : planes r ≤ b)
    (mask : p+Ink.size b (extent u.q.labels.length r (target side)) (planes r) < space.base)
    (slack : D+2*r ≤ p) :
    let base := priceBase (u.book nd space) (target side)
    let N := extent u.q.labels.length r (target side)
    Feed s D r (F side) a p base u.q.labels.length →
    ∃ t k, Exec (Ink.program side) s k t ∧ k ≤ buildFee r + Ink.total r N + 5 ∧
      Painted u nd space es side t p ∧
      (∃ v, Frame s v D (2*r) ∧ Away v t p base N (planes r)) ∧
      ∃ xs : List ℕ, Words t D xs ∧ Exact b (costAt u es side ∘ rowTag u side) xs ∧
        Open t D r xs.length ∧ Reader t a side := by
  intro base N hargs
  obtain ⟨ag,clean,span,num⟩ := R.inputs nd space side
  have src := R.stream nd space (target side)
  rw [show Atlas.forward F r (target side) =
    startAt (F side) r side by cases side <;> rfl] at src
  have H := price_room (u.book nd space) (target side) width mask
  obtain ⟨t,k,ex,lim,fr,points,arr⟩ := Ink.run hargs side H ag src num span slack (fun i => clean _)
  exact ⟨_,_,ex,lim,fun j hj => located (points j hj),fr,arr⟩

theorem Painted.left (image : Painted u nd space es false t p) (hn : u.NormalTags)
    (j : ℕ) (hj : j < u.q.labels.length) :
    let X := costAt u es false
    let l := u.q.v₀.free u.q.labels[j]
    Charged (u.book nd space) lf t p j (serial (X ∘ u.state.b₀) (observed X l)) l.isLeft := by
  intro X l
  let book := u.book nd space
  have get : (book.group (target false))[j]? = some (false,l) := by
    change (u.q.labels.map (fun k => (false,u.q.v₀.free k)))[j]? = some (false,l)
    rw [List.getElem?_map,List.getElem?_eq_getElem hj];rfl
  have key : tagAt book u.p (target false) j = u.p.tag l := by
    rw [tagAt,Atlas.tags,List.getElem?_map,get];rfl
  have value : valueAt book X (target false) j = X l := by rw [valueAt,get];rfl
  have bit : active (!false) u.q.labels.length (u.p.tag l) = l.isLeft := by
    cases l with
    | inl e => simp [active,hn.1 e]
    | inr k => simp [active,hn.2 k]
  have raw := image j hj
  rw [key,value,price,bit] at raw
  exact raw

theorem Painted.right (image : Painted u nd space es true t p) (j : Fin r) :
    let Y := costAt u es true
    Charged (u.book nd space) rb t p j.val
      (serial (Y ∘ u.state.b₁) (Y (u.state.b₁ j))) true := by
  intro Y
  let book := u.book nd space
  have get : (book.group (target true))[j.val]? = some (true,u.state.b₁ j) := by
    change ((List.finRange r).map (fun i => (true,u.q.v₁.basic i)))[j.val]? = _
    rw [List.getElem?_map,List.getElem?_eq_getElem (by simp),List.getElem_finRange,
      u.q.grid.right];rfl
  have val : valueAt book Y (target true) j.val = Y (u.state.b₁ j) := by
    rw [valueAt,get];rfl
  have raw := image j.val j.isLt
  rw [val] at raw
  exact raw

end WMI.GX.Net.Physical.Book.Link.Build.Plate

import WMI.GXInkStage

/-!
# A stage-level input interface independent of the original rank

The same physical scans apply to a full problem and to a reduced
ordered ground set, even when fewer than r original columns remain.
A basis and the forward tapes are those of the actual stage; there is
no supposition of admissibility of a new, compact synthetic problem.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Plate
open WMI.RAM Lane Ink WMI.GX.Net.Priority WMI.Search

variable {E K : Type} [Field K] [DecidableEq E] {r b D a p : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s t : State b} {F : Bool → ℕ}
variable {es : List Event} {f : V E r → Bool}

def costAt (u : Stage c E E) (es : List Event) (side : Bool) : Labels E r :=
  if side then u.p.editedRight u.state es u.y else u.p.editedLeft u.state es u.x

def rowTag (u : Stage c E E) (side : Bool) :=
  if side then u.state.b₁ else u.state.b₀

structure Base (u : Stage c E E) (s : State b) (a D : ℕ) (es : List Event)
    (f : V E r → Bool) (F : Bool → ℕ) : Prop where
  hr : 0 < r
  align : Edit.Aligned u.p u.q.labels
  after : Edit.After u s a es f
  fit : a+8*(u.q.labels.length+r) ≤ D
  limit : D < 2^b
  clean : ∀ side l, Clean b r (costAt u es side l)
  low : ∀ side, F side+r+u.q.labels.length ≤ D
  present : ∀ nd (space : Space u.q.labels.length r b), Atlas.Present s (Atlas.tags (u.book nd space) u.p) r F

theorem Base.tag (R : Base u s a D es f F) (l : E ⊕ Fin r) :
    u.p.tag l < u.q.labels.length+r := by
  cases l with
  | inl e => exact (R.align.normal.1 e).trans_le (Nat.le_add_right _ _)
  | inr i => rw [R.align.normal.2];exact Nat.add_lt_add_left i.isLt _

theorem Base.price (R : Base u s a D es f F) (side : Bool) (l : E ⊕ Fin r) :
    atPrice s a (u.p.tag l) side (costAt u es side l) := by
  have got := R.align.exists_at u.q.hl (side,l)
  have read := Edit.encode_slot (R.after _ _ (by rw [List.getElem?_map,got];rfl))
  have price := congrArg Edit.Cell.price read
  unfold atPrice
  rw [show a+8*u.p.tag l+4*side.toNat=a+4*Edit.recordId side (u.p.tag l) by
    unfold Edit.recordId;omega]
  cases side <;> exact price

theorem Base.below (R : Base u s a D es f F) (role : Bank) :
    Atlas.forward F r role + extent u.q.labels.length r role ≤ D := by
  have := R.low role.1
  unfold Atlas.forward extent
  split <;> omega

theorem Base.stream (R : Base u s a D es f F)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) (role : Bank) :
    let book := u.book nd space
    Tape s D (Atlas.forward F r role) a (extent u.q.labels.length r role)
      r role.1 (tagAt book u.p role) (valueAt book (costAt u es role.1) role) := by
  intro book
  have nms (j : ℕ) (hj : j < extent u.q.labels.length r role) :=
    names book u.p (costAt u es role.1) role hj
  refine ⟨R.below role,?_,?_,?_,?_⟩
  · intro j hj
    obtain ⟨v,_,_,ht,_⟩ := nms j hj
    rw [ht]
    have := R.tag v.2
    have := R.fit
    omega
  · intro j hj
    obtain ⟨v,_,tag,_,_⟩ := nms j hj
    exact (R.present nd space role j _ tag).2
  · intro j hj
    obtain ⟨v,_,_,ht,hv⟩ := nms j hj
    rw [ht,hv]
    exact R.price _ _
  · intro j hj
    obtain ⟨v,_,_,_,hv⟩ := nms j hj
    rw [hv]
    exact R.clean _ _

theorem Base.inputs (R : Base u s a D es f F)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) (side : Bool) :
    Agenda s D r (F side) a side (List.ofFn (costAt u es side ∘ rowTag u side)) ∧
    (∀ l, Clean b r (costAt u es side l)) ∧ bits r < b ∧ u.q.labels.length < 2^b := by
  refine ⟨?_,R.clean side,(R.clean side (.inr ⟨0,R.hr⟩)).span,
    by have := R.fit;have := R.limit;omega⟩
  intro j x hj
  have lt : j < r := by
    by_contra! hi
    rw [List.getElem?_eq_none (by simpa using hi)] at hj;contradiction
  rw [List.getElem?_eq_getElem (by simpa using lt),List.getElem_ofFn,Option.some.injEq] at hj
  subst x
  let l := rowTag u side ⟨j,lt⟩
  have eq : ((u.book nd space).side side).basic = rowTag u side := by
    cases side
    · exact u.q.grid.left
    · exact u.q.grid.right
  refine ⟨by have := R.low side;omega,R.clean side l,u.p.tag l,
    by have := R.fit;have := R.tag l;omega,?_,R.price side l⟩
  have get : (Atlas.tags (u.book nd space) u.p (side,false))[j]? = some (u.p.tag l) := by
    change (((List.finRange r).map fun k => (side,((u.book nd space).side side).basic k)).map
       fun v => u.p.tag v.2)[j]? = _
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem (by simpa using lt),
        List.getElem_finRange,eq];rfl
  exact (R.present nd space _ _ _ get).2

theorem Base.keep (R : Base u s a D es f F) (hold : ∀ x, x.val < D → t.mem x = s.mem x) :
    Base u t a D es f F := by
  have bound := R.limit
  refine ⟨R.hr,R.align,?_,R.fit,R.limit,R.clean,R.low,?_⟩
  · apply Emit.Old.keep R.after
    · rw [List.length_map,Link.size];have := R.fit;omega
    · intro x _ hx
      rw [List.length_map,Link.size] at hx
      exact hold x (by have := R.fit;omega)
  intro nd space role
  have low : Atlas.forward F r role + (Atlas.tags (u.book nd space) u.p role).length ≤ D :=
    by rw [Atlas.tag_length];exact R.below role
  exact (R.present nd space role).keep (low.trans_lt bound)
    (fun x _ hx => hold x (hx.trans_le low))


theorem Base.grid (R : Base u s a D es f F)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) (hp : D ≤ p) :
    Atlas.Layout (Atlas.tags (u.book nd space) u.p) p u.q.labels.length r F := by
  refine ⟨Atlas.tag_nodup _ _,Atlas.tag_length _ _,Atlas.tag_bound R.tag,
    Atlas.tag_apart _ _,?_⟩
  intro role
  rw [Atlas.tag_length]
  exact (R.below role).trans hp

theorem Base.directory (R : Base u s a D es f F)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) (hp : D ≤ p)
    (fit : p+8*(u.q.labels.length+r) < 2^b)
    (args : Atlas.Args s p u.q.labels.length r (planes r) F space.dist) :
    ∃ t k, Exec Atlas.run s k t ∧ k ≤ Atlas.amount u.q.labels.length r ∧
      Slots (u.book nd space) u.state t p (Link.ordered u.p u.q.labels) ∧
      Frame s t p (8*(u.q.labels.length+r)) ∧
      (∀ j, Atlas.edits j = false → t.reg j = s.reg j) := by
  obtain ⟨t,k,e,hk,_,fr,image⟩ := Atlas.all args (R.grid nd space hp) (R.present nd space) fit
  exact ⟨t,k,e,hk,Atlas.directory R.align image,fr,Atlas.saved e⟩

end WMI.GX.Net.Physical.Book.Link.Build.Plate

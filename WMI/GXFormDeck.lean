import WMI.GXFormKeep

/-! # One generated deck for the packed shortest path program -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream WMI.Search WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)
variable {E K : Type} [Field K] [DecidableEq E] {r b q x a y z i D : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s t v : State b} {F : Bool → ℕ} {side : Bool}
variable {es : List Event} {f : V E r → Bool} {codec : WMI.Packed.Codec K}
variable {nd : u.q.labels.Nodup} {S : Space u.q.labels.length r b}

theorem deck_ready (h : Fits (u.book nd S) q x (codec.index 0))
    (first : Entries u nd S es q x (codec.index 0) false s)
    (second : Entries u nd S es q x (codec.index 0) true s)
    (panels : Panels (u.book nd S) q x codec s) (names : u.NormalTags)
    (header : Armed (u.book nd S) q x t) (mem : t.mem=s.mem) :
    Dispatch.Deck (u.book nd S) u.state (Plate.costAt u es false) (Plate.costAt u es true) t := by
  let G := u.book nd S
  let T := rack G q x
  have addr (a : Bank) (j : ℕ) : Dispatch.addr t a j = T.deck a+10*j := by
    rw [Dispatch.addr,header.decks]
  have low (a : Bank) (j : ℕ) (hj : j < (G.group a).length) :
      Dispatch.addr t a j+10 ≤ G.space.base := by
    rw [addr]
    have h₁ : T.deck a + 10*extent G.labels.length r a ≤ T.maskBase := (h.deck a).2.1
    have h₂ : T.maskBase < G.space.base := (h.deck a).2.2
    rw [group_size] at hj
    omega
  refine ⟨header.outputs,low,?_⟩
  intro a j v hv
  apply Desc.Card.keep (s:=s) _ (Still.of_mem mem) (low a j (List.getElem?_eq_some_iff.mp hv).choose)
  rw [addr]
  rcases a with ⟨right,free⟩
  cases right <;> cases free
  · have hj := (List.getElem?_eq_some_iff.mp hv).choose
    rw [group_size] at hj
    let i : Fin r := ⟨j,hj⟩
    have vertex : (false,u.state.b₀ i) = v := by
      change ((List.finRange r).map fun k => (false,u.q.v₀.basic k))[j]? = _ at hv
      rw [List.getElem?_map,List.getElem?_eq_getElem (by simp;exact i.isLt),
        List.getElem_finRange,u.q.grid.left] at hv
      exact Option.some.inj hv
    subst v
    exact Plate.left_card (h.cap false) names first.rows first.masks i
      (fun l hl => h.convert (side:=false) i.isLt hl panels.code (panels.left i l hl))
  · exact Plate.Pair.cards names first.mates hv
  · exact Plate.Pair.cards names second.mates hv
  · have hj : j < u.q.labels.length := by
      have ht := (List.getElem?_eq_some_iff.mp hv).choose;rw [group_size] at ht;exact ht
    have vertex : (true,u.q.v₁.free u.q.labels[j]) = v := by
      change (u.q.labels.map fun k => (true,u.q.v₁.free k))[j]? = _ at hv
      rw [List.getElem?_map,List.getElem?_eq_getElem hj] at hv
      exact Option.some.inj hv
    subst v
    exact Plate.right_card (h.cap true) names second.rows second.masks j hj
      (fun i => h.convert (side:=true) hj i.isLt panels.code (panels.right j hj i))

end WMI.GX.Net.Physical.Book.Link.Build.Form

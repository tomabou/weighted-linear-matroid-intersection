import WMI.GXFormDeck

/-! # Disjoint writes into the four generated decks -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream WMI.Search WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)
open WMI.PivotCache.Bank (Controls)
variable {E K : Type} [Field K] [DecidableEq E] {r b q x a y z i D : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s t v : State b} {F : Bool → ℕ} {side : Bool}
variable {es : List Event} {f : V E r → Bool} {codec : WMI.Packed.Codec K}
variable {nd : u.q.labels.Nodup} {S : Space u.q.labels.length r b}

variable {G : Book E K r b}

omit [Field K] [DecidableEq E] in
theorem Changes.ofSource {w : State b} (dict : Frame s v (rack G q x).dictionary (2*r))
    (ink : Ink.Away v w ((rack G q x).mask side) (Ink.priceBase G (target side))
      (extent G.labels.length r (target side)) (planes r))
    (deck : Frame w t ((rack G q x).deck (roles side))
      (10*extent G.labels.length r (roles side))) :
    Changes G q x side s t := by
  let T := rack G q x
  let A := target side
  have low : G.space.lo A ≤ Ink.priceBase G A :=
    (inside_port (Nat.zero_le (G.count A)) (p:=moving A)
      (by unfold moving;split <;> decide)).1
  have hi := (inside_port (le_refl (G.count A)) (p:=moving A)
    (by unfold moving;split <;> decide)).2
  rw [Ink.packetLoc,Book.count,group_size] at hi
  intro y da db dc dd
  have dw : y.val < T.mask side ∨
      T.mask side+Ink.size b (extent G.labels.length r A) (planes r) ≤ y.val := by
    cases side <;> exact dc
  exact (deck y (db (roles side) rfl)).trans
    ((ink y dw (dd.imp (·.trans_le low) (fun h => (Nat.le_add_right _ _).trans (hi.trans h)))).trans
      (dict y da))

omit [Field K] [DecidableEq E] in
theorem Changes.ofPair (deck : Frame s t ((rack G q x).deck (target side))
    (10*extent G.labels.length r (target side))) : Changes G q x side s t :=
  fun y _ db _ _ => deck y (db (target side) rfl)

theorem mate_keeps (h : Fits (u.book nd S) q x z)
    (rows : let T := rack (u.book nd S) q x
            Plate.Marked u nd S es side s (T.deck (roles side)) (T.mask side)
              (T.support side+z) (T.stride side) q)
    (masks : Plate.Painted u nd S es side s ((rack (u.book nd S) q x).mask side))
    (fr : Frame s t ((rack (u.book nd S) q x).deck (target side))
      (10*extent u.q.labels.length r (target side)))
    (mates : Plate.Records Plate.Pair.layout t ((rack (u.book nd S) q x).deck (target side))
      (extent u.q.labels.length r (target side)) (Plate.Pair.Printed u nd S es side)) :
    Entries u nd S es q x z side t := by
  let T := rack (u.book nd S) q x
  refine ⟨deck_keep (A:=side) (L:=side) h rfl rows ?_,mask_keep h masks ?_ ?_,mates⟩
  · intro y lo hi
    apply fr
    rcases lt_or_gt_of_ne (show number (roles side) ≠ number (target side) by
      cases side <;> decide) with l | l
    · exact .inl (hi.trans_le (T.deck_order l))
    · exact .inr ((T.deck_order l).trans lo)
  · exact fun y lo _ => fr y (.inr ((T.deck_high _).trans ((h.mask side).1.trans lo)))
  · exact fun y lo _ => fr y (.inr ((T.deck_high _).trans
      ((h.deck (target side)).2.2.le.trans ((Nat.le_add_right _ _).trans lo))))

end WMI.GX.Net.Physical.Book.Link.Build.Form

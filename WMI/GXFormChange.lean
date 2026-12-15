import WMI.GXFormPanels
import WMI.GXFormPins

/-! # Sparse write footprint of a complete oriented rack pass -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)
variable {E K : Type} {r b q x z j : ℕ} {s t v : State b} {side : Bool}
variable {G : Book E K r b} {T : Rack.Layout}

def Changes (G : Book E K r b) (q x : ℕ) (side : Bool) (s t : State b) :=
  let T := rack G q x
  ∀ y : Word b, (y.val < T.dictionary ∨ T.deckBase ≤ y.val) →
    (∀ a : Bank, a.1=side → y.val < T.deck a ∨ T.deckEnd a ≤ y.val) →
    (y.val < T.mask side ∨ T.maskEnd side ≤ y.val) →
    (y.val < G.space.lo (target side) ∨ G.space.hi (target side) ≤ y.val) →
    t.mem y = s.mem y

theorem Changes.trans (l : Changes G q x side s t) (r : Changes G q x side t v) :
    Changes G q x side s v := fun y a b c d => (r y a b c d).trans (l y a b c d)

theorem Changes.same (he : t.mem=s.mem) : Changes G q x side s t :=
  fun y _ _ _ _ => congrFun he y

theorem Changes.low (ch : Changes G q x side s t) (h : Fits G q x z) :
    ∀ y, y.val < (rack G q x).dictionary → t.mem y = s.mem y := by
  intro y hy
  let T := rack G q x
  have sub : T.dictionary ≤ T.deckBase := Nat.le_add_right _ _
  have sub' : T.deckBase ≤ T.maskBase := Nat.le_add_right _ _
  have lt : T.dictionary < G.space.base := h.slots
  have lo : G.space.base ≤ G.space.lo (target side) := Nat.le_add_right _ _
  refine ch y (.inl hy) (fun a _ => .inl ?_) (.inl ?_) (.inl ((hy.trans lt).trans_le lo))
  · exact hy.trans_le (sub.trans (T.deck_low a))
  · exact hy.trans_le (sub.trans (sub'.trans (h.mask side).1))

theorem Changes.tail (ch : Changes G q x side s t) (_h : Fits G q x z) {y : Word b}
    (after : (rack G q x).supportBase ≤ y.val)
    (away : y.val < G.space.lo (target side) ∨ G.space.hi (target side) ≤ y.val) :
    t.mem y=s.mem y := by
  let T := rack G q x
  have edge : T.maskBase ≤ y.val :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans after)
  exact ch y (.inr ((Nat.le_add_right _ _).trans edge))
    (fun a _ => .inr ((T.deck_high a).trans edge)) (.inr ((T.mask_high _).trans after)) away

theorem Changes.outside (ch : Changes G q x side s t) (h : Fits G q x z)
    (y : Word b) (hy : y.val < x ∨ G.limit ≤ y.val) : t.mem y=s.mem y := by
  rcases hy with lo|hi
  · exact ch.low h _ (lo.trans_le (Nat.le_add_right _ _))
  · apply ch.tail h
    · have hw := h.arena
      have hv : G.space.base ≤ G.limit :=
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
      rw [hw] at hv
      exact ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        (Nat.le_add_right _ _))).trans (hv.trans hi)
    · exact .inr ((G.frame_hi _).trans
        (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hi))

theorem Changes.deck (ch : Changes G q x side s t) (h : Fits G q x z)
    (a : Bank) (ne : a.1 ≠ side) (y : Word b)
    (lo : (rack G q x).deck a ≤ y.val) (hi : y.val < (rack G q x).deckEnd a) :
    t.mem y=s.mem y := by
  let T := rack G q x
  have low := (T.deck_low a).trans lo
  have high := hi.trans_le (T.deck_high _)
  have hh := (h.deck a).2.2
  have hh' : G.space.base ≤ G.space.lo (target side) := Nat.le_add_right _ _
  refine ch y (.inr low) ?_ (.inl (high.trans_le (h.mask side).1))
    (.inl ((high.trans hh).trans_le hh'))
  intro d hd
  have neq : number a ≠ number d := by
    rcases a with ⟨ax,ay⟩;rcases d with ⟨dx,dy⟩
    simp only [number] at *
    cases ax <;> cases dx <;> cases ay <;> cases dy <;> first | decide | contradiction
  rcases lt_or_gt_of_ne neq with l|r
  · exact .inl (hi.trans_le (T.deck_order l))
  · exact .inr ((T.deck_order r).trans lo)

theorem Changes.mask (ch : Changes G q x side s t) (h : Fits G q x z)
    (i : Bool) (ne : i ≠ side) (y : Word b)
    (lo : (rack G q x).mask i ≤ y.val) (hi : y.val < (rack G q x).maskEnd i) :
    t.mem y=s.mem y := by
  let T := rack G q x
  have low := (h.mask i).1.trans lo
  have high := hi.trans (T.mask_strict i)
  rw [←h.arena] at high
  refine ch y (.inr ((Nat.le_add_right _ _).trans low))
    (fun a _ => .inr ((T.deck_high a).trans low)) ?_
    (.inl (high.trans_le (Nat.le_add_right _ _)))
  cases i <;> cases side
  · contradiction
  · exact .inl (hi.trans_eq T.masks)
  · exact .inr (T.masks.le.trans lo)
  · contradiction

theorem Changes.arena (ch : Changes G q x side s t) (h : Fits G q x z)
    (i : Bool) (ne : i ≠ side) (y : Word b)
    (lo : G.space.lo (target i) ≤ y.val) (hi : y.val < G.space.hi (target i)) :
    t.mem y=s.mem y := by
  apply ch.tail h
  · have edge : G.space.base ≤ y.val := (Nat.le_add_right _ _).trans lo
    rw [h.arena] at edge
    exact ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      (Nat.le_add_right _ _))).trans edge
  · exact (G.space.sep (show target i ≠ target side by
      intro e;exact ne (congrArg Prod.fst e))).imp (hi.trans_le ·) (·.trans lo)

end WMI.GX.Net.Physical.Book.Link.Build.Form

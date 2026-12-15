import WMI.GXFormChange

/-! # Linking the two disjoint activation sweeps on one memory image -/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream WMI.Search WMI.GX.Net.Priority
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)
variable {E K : Type} [Field K] [DecidableEq E] {r b q x a y z i D : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u : Stage c E E} {s t v : State b} {F : Bool → ℕ} {side : Bool}
variable {es : List Event} {f : V E r → Bool} {codec : WMI.Packed.Codec K}
variable {nd : u.q.labels.Nodup} {S : Space u.q.labels.length r b}

structure Entries (u : Stage c E E) (nd : u.q.labels.Nodup) (S : Space u.q.labels.length r b)
    (es : List Event) (q x z : ℕ) (side : Bool) (s : State b) : Prop where
  rows : let T := rack (u.book nd S) q x
         Plate.Marked u nd S es side s (T.deck (roles side)) (T.mask side)
           (T.support side+z) (T.stride side) q
  masks : Plate.Painted u nd S es side s ((rack (u.book nd S) q x).mask side)
  mates : Plate.Records Plate.Pair.layout s ((rack (u.book nd S) q x).deck (target side))
    (extent u.q.labels.length r (target side)) (Plate.Pair.Printed u nd S es side)

omit [DecidableEq E] in
theorem deck_keep {A L : Bool} {rs : List Reg} {P : ℕ → State b → Prop}
    (h : Fits (u.book nd S) q x z) (len : rs.length=10)
    (read : Plate.Records rs s ((rack (u.book nd S) q x).deck (A,L))
      (extent u.q.labels.length r (A,L)) P)
    (keep : ∀ y, ((rack (u.book nd S) q x).deck (A,L)) ≤ y.val →
      y.val < (rack (u.book nd S) q x).deckEnd (A,L) → t.mem y = s.mem y) :
    Plate.Records rs t ((rack (u.book nd S) q x).deck (A,L))
      (extent u.q.labels.length r (A,L)) P := by
  have hv := (h.deck (A,L)).2
  exact read.keep len (hv.1.trans_lt (hv.2.trans h.base_lt)) keep

theorem mask_keep (h : Fits (u.book nd S) q x z)
    (read : Plate.Painted u nd S es side s ((rack (u.book nd S) q x).mask side))
    (mask : ∀ y, (rack (u.book nd S) q x).mask side ≤ y.val →
      y.val < (rack (u.book nd S) q x).maskEnd side → t.mem y = s.mem y)
    (arena : ∀ y, S.lo (target side) ≤ y.val →
      y.val < S.hi (target side) → t.mem y = s.mem y) :
    Plate.Painted u nd S es side t ((rack (u.book nd S) q x).mask side) := by
  let G := u.book nd S
  let T := rack G q x
  intro j hj
  have hv := read j hj
  have kp := packet S.positive hj
  have ok : j/b < G.count (target side) := by rw [Book.count,group_size];exact kp
  obtain ⟨lo,hi⟩ := inside_port ok.le (p:=moving (target side))
    (by unfold moving;split <;> decide)
  have cap : S.hi (target side) < 2^b := S.fit _
  refine ⟨⟨hv.price.1,?_⟩,?_⟩
  · intro k hk
    have safe : (G.space.plan (target side)).atP (j/b) (moving (target side))+k <
        G.space.hi (target side) :=
      (Nat.add_lt_add_left hk _).trans_le hi
    have eq := arena _ (show S.lo (target side) ≤
        (word b ((G.space.plan (target side)).atP (j/b) (moving (target side))+k)).val by
      rw [word_exact (safe.trans cap)];exact lo.trans (Nat.le_add_right _ _))
      (by rw [word_exact (safe.trans cap)];exact safe)
    rw [eq];exact hv.price.2 k hk
  · have pos : 0 < planes r := by unfold planes;omega
    have low : T.mask side+j/b*planes r < T.maskEnd side := by
      have hh : j/b*planes r < T.maskWords side := by
        cases side <;> exact Nat.mul_lt_mul_of_pos_right kp pos
      exact Nat.add_lt_add_left hh _
    have fit := (low.trans (T.mask_strict side)).trans
      (show T.base < 2^b by rw [←h.arena];exact h.base_lt)
    rw [mask _ (by rw [word_exact fit];exact Nat.le_add_right _ _)
      (by rw [word_exact fit];exact low)]
    exact hv.bit

theorem Entries.keep {i : Bool} (first : Entries u nd S es q x z i s)
    (ch : Changes (u.book nd S) q x side s t) (h : Fits (u.book nd S) q x z) (ne : i ≠ side) :
    Entries u nd S es q x z i t :=
  ⟨deck_keep (A:=i) (L:=i) h rfl first.rows (ch.deck h (roles i) ne),
    mask_keep h first.masks (ch.mask h i ne) (ch.arena h i ne),
    deck_keep (A:=i) (L:=!i) h rfl first.mates (ch.deck h (target i) ne)⟩

end WMI.GX.Net.Physical.Book.Link.Build.Form

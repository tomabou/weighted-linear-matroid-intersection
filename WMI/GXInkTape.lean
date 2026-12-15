import WMI.GXInkSpace

/-!
# Slot-tag and signed-price inputs for both role sweeps

All four tapes are projections of existing numerical labels and the
single chronological edit response. The projections below merely name
the physical slots: neither a sequence of prices nor a tag permutation
is given separately.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Ink
open WMI.RAM WMI.Contract WMI.Cost WMI.Cost.Trace WMI.GX.Net.Priority
open WMI.PivotCache WMI.Search

variable {F : Type} [Field F] {r n b q g h d i D a : ℕ}
variable {s : State b} {e : F ≃ Fin q} {hb : logUnit n ≤ b}
variable {A : Problem F r n} {m : Match A d (i+1)} {u : Solver.Phase m}
variable {B : Twin.Book F r n}
variable {es : List Event} {f : V (Solver.Ground n r) r → Bool}

structure Ready (u : Solver.Phase m) (s : State b) (a D : ℕ) (es : List Event)
    (e : F ≃ Fin q) (B : Twin.Book F r n) (g h : ℕ) (hb : logUnit n ≤ b)
    (f : V (Solver.Ground n r) r → Bool) : Prop where
  bounds : Rebase.Range r n d b
  active : Rebase.Active m
  stamp : Rebase.Stamp u
  align : Edit.Aligned u.p u.q.labels
  after : Edit.After u s a es f
  present : Twin.Present e B s hb g h
  maps : Agrees B u
  below : SlotsInit.stop r n ≤ D
  price : a+8*Seed.cols r n ≤ D
  small : D < 2^b

theorem Ready.stream (R : Ready u s a D es e B g h hb f)
    (nd : u.q.labels.Nodup) (space : Space u.q.labels.length r b) (role : Bank) :
    let book := u.book nd space
    Tape s D (Atlas.forward (Atlas.sources r n) r role) a (extent u.q.labels.length r role)
      r role.1 (tagAt book u.p role) (valueAt book (edited u es role.1) role) := by
  intro book
  have grid := Atlas.dimensions R.maps R.stamp nd space R.below
  have cap : Seed.cols r n < 2^b := by have := R.small;have := R.price;omega
  have src := Atlas.table_ready R.present R.maps R.stamp cap nd space role
  have nms (j : ℕ) (hj : j < extent u.q.labels.length r role) :=
    names book u.p (edited u es role.1) role hj
  constructor
  · simpa only [grid.len] using grid.below role
  · intro j hj
    obtain ⟨v,_,_,ht,_⟩ := nms j hj
    rw [ht,R.maps.tags]
    have := R.price
    have := ((Seed.index r n) v.2).isLt
    omega
  · intro j hj
    obtain ⟨v,_,tag,_,_⟩ := nms j hj
    exact (src j _ tag).2
  · intro j hj
    obtain ⟨v,_,_,ht,hv⟩ := nms j hj
    rw [ht,hv]
    exact price_at R.align R.after _ _
  · intro j hj
    obtain ⟨v,_,_,_,hv⟩ := nms j hj
    rw [hv]
    exact edited_clean R.bounds R.active R.stamp R.present.space.pos _ _ _

theorem Ready.inputs (R : Ready u s a D es e B g h hb f) (side : Bool) :
    Agenda s D r (SlotsInit.index side r n) a side
      (List.ofFn (edited u es side ∘ basis u side)) ∧
    (∀ l, Clean b r (edited u es side l)) ∧ bits r < b ∧ u.q.labels.length < 2^b := by
  have hr := R.present.space.pos
  have clean := edited_clean R.bounds R.active R.stamp hr es side
  refine ⟨agenda_of_tape R.bounds R.active R.stamp hr R.align R.after R.present R.maps side
    R.below R.price,clean,(clean (.inr ⟨0,hr⟩)).span,?_⟩
  rw [R.stamp.labels,Solver.length]
  have h := R.price
  unfold Seed.cols at h
  have := R.small
  omega

end WMI.GX.Net.Physical.Book.Link.Build.Ink

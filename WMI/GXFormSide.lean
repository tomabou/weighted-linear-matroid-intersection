import WMI.GXFormWrite

/-! # Complete exchange and mate activation on one side -/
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

structure Resident (u : Stage c E E) (nd : u.q.labels.Nodup) (S : Space u.q.labels.length r b)
    (es : List Event) (a x y : ℕ) (f : V E r → Bool) (F : Bool → ℕ) (s : State b) : Prop where
  header : Header s r u.q.labels.length x a y F (u.q.top+es.length)
  base : Plate.Base u s a x es f F
  low : y+u.q.labels.length ≤ x
  wages : ∀ j, s.mem (word b (y+u.p.tag (.inl j))) = Signed.enc b (c.w j)
  slots : Slots (u.book nd S) u.state s x (Link.ordered u.p u.q.labels)

theorem Resident.increase (R : Resident u nd S es a x y f F s)
    (h : Fits (u.book nd S) q x z) :
    Plate.Base u s a (rack (u.book nd S) q x).dictionary es f F :=
  ⟨R.base.hr,R.base.align,R.base.after,R.base.fit.trans (Nat.le_add_right _ _),
   h.slots.trans h.base_lt,R.base.clean,fun i => (R.base.low i).trans (Nat.le_add_right _ _),
   R.base.present⟩

theorem Resident.keep (R : Resident u nd S es a x y f F s)
    (h : Fits (u.book nd S) q x z)
    (hd : Header t r u.q.labels.length x a y F (u.q.top+es.length))
    (ch : Changes (u.book nd S) q x side s t) : Resident u nd S es a x y f F t := by
  have prev (w) (hw : w.val < x) := ch.low h w (hw.trans_le (Nat.le_add_right _ _))
  refine ⟨hd,R.base.keep prev,R.low,?_,?_⟩
  · intro j
    have low := (Nat.add_lt_add_left (R.base.align.normal.1 j) y).trans_le R.low
    rw [prev _ (by rw [word_exact (low.trans R.base.limit)];exact low)]
    exact R.wages j
  · have cap : x+8*(u.q.labels.length+r) < 2^b := h.slots.trans h.base_lt
    exact R.slots.keep (by rw [Link.size];omega)
      (fun w _ hw => ch.low h w (by rw [Link.size] at hw
                                    change w.val < x+8*(u.q.labels.length+r)
                                    omega))

def sideRun (q z : ℕ) (i : Bool) :=
  Cmd.seq (prep (source q z i)) (.seq (Plate.both i) (.seq (prep (pair i)) Plate.Pair.program))

def sideCost (q z n r : ℕ) (i : Bool) :=
  (code (source q z i)).length + (Plate.budget i n r +
    ((code (pair i)).length + Plate.fee 13 (extent n r (target i))))

theorem one (R : Resident u nd S es a x y f F s)
    (h : Fits (u.book nd S) q x z) (i : Bool) :
    ∃ t k, Exec (sideRun q z i) s k t ∧ k ≤ sideCost q z u.q.labels.length r i ∧
      Resident u nd S es a x y f F t ∧ Controls s t ∧
      Changes (u.book nd S) q x i s t ∧ Entries u nd S es q x z i t := by
  let G := u.book nd S
  let T := rack G q x
  obtain ⟨b₀,e₀,w₀,h₀⟩ := setup R.header (source_ok q z i)
  have R₀ := R.keep h h₀ (Changes.same (side:=i) w₀.mem)
  obtain ⟨feed,extra⟩ := source_ready (G:=G) (T:=T) rfl h.aspect h.arena i w₀
  have L := (h.deck (roles i)).1
  have U := (h.deck (roles i)).2.1.trans (h.mask i).1
  obtain ⟨b₁,k₁,e₁,c₁,rows,masks,v,w,d₀,d₁,d₂⟩ :=
    Plate.executeBoth (R₀.increase h) i nd S h.wide (h.mask i).2
      (L.trans ((Nat.le_add_right _ _).trans U)) extra feed L U
  obtain ⟨h₁,m₁⟩ := held h₀ e₁ (source_safe i)
  have ch : Changes G q x i b₀ b₁ := Changes.ofSource d₀ d₁ d₂
  obtain ⟨b₂,e₂,w₂,h₂⟩ := setup h₁ (pair_ok i)
  have ch₀ := (Changes.same w₀.mem).trans ch
  have ch₂ := ch₀.trans (Changes.same w₂.mem)
  have R₂ := R.keep h h₂ ch₂
  obtain ⟨args,cur⟩ := pair_ready (T:=T) rfl i w₂
  have post := (h.deck (target i)).2
  obtain ⟨t,k₃,e₃,c₃,hold,rec'⟩ :=
    Plate.Pair.print R₂.base R₂.wages R₂.slots args
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (h.deck (target i)).1))
      ((Nat.le_add_right _ _).trans (h.deck (target i)).1)
      (R₂.low.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        (h.deck (target i)).1))) cur (post.1.trans_lt (post.2.trans h.base_lt))
  obtain ⟨h₃,m₃⟩ := held h₂ e₃ pair_safe
  have ch₃ : Changes G q x i s t := ch₂.trans (Changes.ofPair hold.mem)
  refine ⟨_,_,.seq e₀ (.seq e₁ (.seq e₂ e₃)),Nat.add_le_add_left
    (Nat.add_le_add c₁ (Nat.add_le_add_left c₃ _)) _,R.keep h h₃ ch₃,?_,ch₃,?_⟩
  · exact fun j hj => (m₃ j hj).trans ((w₂.stable.controls j hj).trans
      ((m₁ j hj).trans (w₀.stable.controls j hj)))
  · exact mate_keeps h rows masks (fun j hj => (hold.mem j hj).trans (congrFun w₂.mem j)) rec'

end WMI.GX.Net.Physical.Book.Link.Build.Form

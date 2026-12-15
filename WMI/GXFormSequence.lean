import WMI.GXFormSide

/-! # Activation sequence from a typed memory image -/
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

structure Setup (u : Stage c E E) (es : List Event) (a x y : ℕ)
    (f : V E r → Bool) (F : Bool → ℕ) (s : State b) : Prop where
  pins : Start s r u.q.labels.length x a y F (u.q.top+es.length)
  base : Plate.Base u s a x es f F
  low : y+u.q.labels.length ≤ x
  wages : ∀ j, s.mem (word b (y+u.p.tag (.inl j))) = Signed.enc b (c.w j)

def before (q : ℕ) := Cmd.seq RackCount.code (.seq (prep (atlas q)) Atlas.run)
def directoryCost (q b n r : ℕ) :=
  (42*b+5*n+5*r+49) + ((code (atlas q)).length + Atlas.amount n r)

theorem directory (R : Setup u es a x y f F s)
    (h : Fits (u.book nd S) q x z) :
    ∃ t k, Exec (before q) s k t ∧ k ≤ directoryCost q b u.q.labels.length r ∧
      Resident u nd S es a x y f F t ∧ Controls s t ∧
      Frame s t x (8*(u.q.labels.length+r)) := by
  let G := u.book nd S
  let T := rack G q x
  obtain ⟨b₀,k₀,e₀,c₀,h₀,m₀,p₀⟩ := openHeader h R.pins
  obtain ⟨b₁,e₁,w₁,h₁⟩ := setup h₀ (atlas_ok q)
  have m₁ := w₁.mem.trans m₀
  have R₁ : Plate.Base u b₁ a x es f F := R.base.keep (fun j _ => congrFun m₁ j)
  have args := atlas_ready (S:=S) (T:=T) rfl h.aspect h.arena w₁
  obtain ⟨t,k,e₂,c₂,slot,fr,_⟩ :=
    R₁.directory nd S (le_refl _) (h.slots.trans h.base_lt) args
  obtain ⟨h₂,p₂⟩ := held h₁ e₂ atlas_safe
  have mem : Frame s t x (8*(u.q.labels.length+r)) :=
    fun j hj => (fr j hj).trans (congrFun m₁ j)
  refine ⟨_,_,.seq e₀ (.seq e₁ e₂),Nat.add_le_add c₀ (Nat.add_le_add_left c₂ _),
    ⟨h₂,R.base.keep (fun j hj => mem j (.inl hj)),R.low,?_,slot⟩,?_,mem⟩
  · intro j
    have lt := (Nat.add_lt_add_left (R.base.align.normal.1 j) y).trans_le R.low
    exact (mem _ (.inl (by rw [word_exact (lt.trans R.base.limit)];exact lt))).trans (R.wages j)
  · exact fun j hj => (p₂ j hj).trans ((w₁.stable.controls j hj).trans (p₀ j hj))

def activate (q z : ℕ) :=
  Cmd.seq (before q) (.seq (sideRun q z false) (sideRun q z true))

def activateCost (q z b n r : ℕ) :=
  directoryCost q b n r + (sideCost q z n r false + sideCost q z n r true)

theorem both_sides (R : Setup u es a x y f F s)
    (h : Fits (u.book nd S) q x (codec.index 0))
    (P : Panels (u.book nd S) q x codec s) :
    let z := codec.index 0
    let G := u.book nd S
    ∃ t k, Exec (activate q z) s k t ∧ k ≤ activateCost q z b u.q.labels.length r ∧
      Resident u nd S es a x y f F t ∧ Controls s t ∧
      (∀ j, j.val < x ∨ G.limit ≤ j.val → t.mem j=s.mem j) ∧
      Panels G q x codec t ∧ Entries u nd S es q x z false t ∧ Entries u nd S es q x z true t := by
  intro z G
  let T := rack G q x
  obtain ⟨b₀,k₀,e₀,c₀,R₀,p₀,m₀⟩ := directory R h
  obtain ⟨b₁,k₁,e₁,c₁,R₁,p₁,w₁,first⟩ := one R₀ h false
  obtain ⟨b₂,k₂,e₂,c₂,R₂,p₂,w₂,second⟩ := one R₁ h true
  have order : T.dictionary ≤ T.supportBase :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  refine ⟨_,_,.seq e₀ (.seq e₁ e₂),Nat.add_le_add c₀ (Nat.add_le_add c₁ c₂),R₂,?_,?_,?_,
    first.keep w₂ h (by decide),second⟩
  · exact fun j hj => (p₂ j hj).trans ((p₁ j hj).trans (p₀ j hj))
  · intro j hj
    have arg := hj.imp_right (((le_of_lt h.slots).trans (before_limit G)).trans ·)
    exact (w₂.outside h _ hj).trans ((w₁.outside h _ hj).trans (m₀ j arg))
  · apply P.keep h
    intro j lo hi
    exact (w₂.tail h lo (.inl (hi.trans_le (Nat.le_add_right _ _)))).trans
      ((w₁.tail h lo (.inl (hi.trans_le (Nat.le_add_right _ _)))).trans
        (m₀ j (.inr (order.trans lo))))

end WMI.GX.Net.Physical.Book.Link.Build.Form

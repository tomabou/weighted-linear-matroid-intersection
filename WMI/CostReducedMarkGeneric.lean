import WMI.PivotMarkRAM

/-!
# Every exposed slot belongs to the old pair of inverse dictionaries

The orientation fixes the relevant physical family: free on the left,
basic on the right. A successful pivot can change that slot's label;
its spent bit stays at the slot, not at the permanent label.
-/
namespace WMI.PivotCache.Rebase.Mark.Generic
open WMI.RAM WMI.Search WMI.Search.Cut WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost.Trace WMI.PivotCache.Rebase.Mark
variable {E F : Type} [Field F] {b r n a p cap lo : ℕ} {s t : State b}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u z : Stage c E E}
  {es : List Event} {σ : E ≃ Fin (n+r)}

private theorem target {g : ℕ} {idx : Bool} {f : Frozen} {xs ys : Seen} {l h : Frozen.Marks}
    (play : f.Plays xs l es ys h) (he : Event.expose idx g ∈ es) :
    ∃ i, g ∈ f.row f.cols idx i := by
  induction play with
  | nil => cases he
  | cons a _ ih =>
    rcases List.mem_cons.mp he with eq|eq
    · subst_vars
      cases a with
      | expose _ scan => exact ⟨_,List.mem_of_find?_eq_some scan⟩
    · exact ih eq

noncomputable def atSlot (u : Stage c E E) (j : ℕ) :=
  if h : j<n+r then
    Event.expose false (u.p.tag (u.q.v₀.free (σ.symm ⟨j,h⟩)))
  else if h' : j<n+r+r then
    Event.expose true (u.p.tag (u.q.v₁.basic ⟨j-(n+r),by omega⟩))
  else .marker 0

theorem atLeft (u : Stage c E E) (j : E) :
    atSlot (σ:=σ) u (σ j).val = .expose false (u.p.tag (u.q.v₀.free j)) := by
  simp only [atSlot,Fin.isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

theorem atRight (u : Stage c E E) (j : Fin r) :
    atSlot (σ:=σ) u (n+r+j.val) = .expose true (u.p.tag (u.q.v₁.basic j)) := by
  have h : ¬n+r+j.val<n+r := by omega
  have h' : n+r+j.val<n+r+r := by omega
  simp only [atSlot,h,dite_false,h',dite_true,Nat.add_sub_cancel_left,Fin.eta]

theorem effect (_u : Stage c E E) {j : ℕ} (hj : j<n+r+r) :
    (∃ x : E, (σ x).val=j) ∨ (∃ x : Fin r, n+r+x.val=j) := by
  by_cases h : j<n+r
  · exact .inl ⟨σ.symm ⟨j,h⟩,by rw [Equiv.apply_symm_apply]⟩
  · exact .inr ⟨⟨j-(n+r),by omega⟩,by dsimp;omega⟩

theorem unique (u : Stage c E E) (i j : ℕ)
    (hi : i<n+r+r) (hj : j<n+r+r) (eq : atSlot (σ:=σ) u i=atSlot (σ:=σ) u j) : i=j := by
  rcases effect (σ:=σ) u hi with ⟨v,rfl⟩ | ⟨v,rfl⟩ <;>
    rcases effect (σ:=σ) u hj with ⟨w,rfl⟩ | ⟨w,rfl⟩ <;>
    simp only [atLeft,atRight,Event.expose.injEq] at eq
  · rw [free_inj u.p u.q.v₀ eq.2]
  · cases eq.1
  · cases eq.1
  · rw [basic_inj u.p u.q.v₁ eq.2]

abbrev leftMap (s : State b) (a : ℕ) (u : Stage c E E) :=
  Parser.Bank s (SlotsInit.inv false r n) a (u.p.tag ∘ u.q.v₀.basic)
    (u.p.tag ∘ u.q.v₀.free) σ

abbrev rightMap (s : State b) (a : ℕ) (u : Stage c E E) :=
  Parser.Bank s (SlotsInit.inv true r n) a (u.p.tag ∘ u.q.v₁.basic)
    (u.p.tag ∘ u.q.v₁.free) σ

variable [DecidableEq F] [DecidableEq E]

theorem trusted (run : u.dispatch=some (cap,es)) (hr : 0<r) (cur : u.q.Cursor lo)
    (L : leftMap (σ:=σ) s a u) (R : rightMap (σ:=σ) s a u) :
    Rules s a r (n+r) (atSlot (σ:=σ) u) (answer (u.liveEntry lo).tape) := by
  obtain ⟨_,_,play,_⟩ := doubling_play u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut hr (u.exact.mp run)
  obtain ⟨_,_,rest⟩ := u.live_total hr cur run
  have sub : answer (u.liveEntry lo).tape ⊆ es := by
    rw [rest]; exact List.subset_append_right _ _
  have free (g : ℕ) (hg : Event.expose false g ∈ answer (u.liveEntry lo).tape) :
      ∃ j, u.p.tag (u.q.v₀.free j)=g := by
    obtain ⟨x,hx⟩ := target play (sub hg)
    obtain ⟨_,_,e,_,he,hm,_⟩ := (Priority.row_left u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut x g).mp hx
    obtain ⟨j,hj⟩ := u.q.v₀.labels.surjective (.inl e)
    cases j with
    | inl i => exact False.elim (hm ⟨i,by rw [←u.q.grid.left];exact hj⟩)
    | inr j => exact ⟨j,by rw [show u.q.v₀.free j=.inl e from hj,he]⟩
  have basic (g : ℕ) (hg : Event.expose true g ∈ answer (u.liveEntry lo).tape) :
      ∃ j, u.p.tag (u.q.v₁.basic j)=g := by
    obtain ⟨x,hx⟩ := target play (sub hg)
    obtain ⟨_,j,_,_,hj,_⟩ := (Priority.row_right u.q.hp u.q.ht u.q.hl u.q.mask u.q.cut x g).mp hx
    exact ⟨j,by rw [u.q.grid.right,hj]⟩
  refine ⟨unique (σ:=σ) u,?_,?_,?_,by rw [Nat.add_sub_cancel];exact L.low,
    by rw [Nat.add_sub_cancel];exact R.low,?_⟩
  · intro j hj
    rcases effect (σ:=σ) u hj with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨_,_,atLeft (σ:=σ) u i⟩
    · exact ⟨_,_,atRight (σ:=σ) u i⟩
  · intro g hg
    obtain ⟨j,rfl⟩ := free g hg
    rw [Nat.add_sub_cancel]
    exact ⟨_,(σ j).isLt,atLeft (σ:=σ) u j,L.pull j⟩
  · intro g hg
    obtain ⟨j,rfl⟩ := basic g hg
    rw [Nat.add_sub_cancel]
    exact ⟨_,j.isLt,atRight (σ:=σ) u j,R.back j⟩
  · rintro g (_|_) hg
    · obtain ⟨j,rfl⟩ := free g hg; exact L.fnd j
    · obtain ⟨j,rfl⟩ := basic g hg; exact R.bnd j

def active (b : ℕ) (flag : Bool) := word b (!flag).toNat

structure Image (s : State b) (a : ℕ) (u : Stage c E E) : Prop where
  left : ∀ j, s.mem (word b (a+(σ j).val)) =
    active b (u.q.mask false (u.p.tag (u.q.v₀.free j)))
  right : ∀ j, s.mem (word b (a+(n+r+j.val))) =
    active b (u.q.mask true (u.p.tag (u.q.v₁.basic j)))

theorem shifted (hit : u.Commit z cap es) (hr : 0<r) (cur : u.q.Cursor lo)
    (I : Image (σ:=σ) s a u)
    (fr : clear (atSlot (σ:=σ) u) (answer (u.liveEntry lo).tape) a (n+r+r) s t) :
    Image (σ:=σ) t a z := by
  obtain ⟨_,_,_,_,h₀,h₁,_,_,_,_,_,_,_,mask,_⟩ := hit.execute hr cur
  have ht := hit.same_tags
  constructor
  · intro j
    rw [fr.2 _ ((σ j).isLt.trans_le (Nat.le_add_right _ _)),
      I.left,atLeft,ht,h₀,mask,physical₀ u.p u.q.hc₀]
    simp only [Sheet.mask₀,active]
    split <;> simp_all
  · intro j
    rw [fr.2 _ (Nat.add_lt_add_left j.isLt _),I.right,atRight,ht,h₁,mask,physical₁]
    simp only [Sheet.mask₁,active]
    split <;> simp_all

end WMI.PivotCache.Rebase.Mark.Generic


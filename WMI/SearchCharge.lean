import WMI.SearchPotential

/-!
# Each ordinary source entry consumes its corresponding target slot

Proof on all prefixes of a chronological DFS, including the prefix
stopped by the first terminal. Match status may change during replay;
the spent bit stays with the physical position.
-/
namespace WMI.Search.Cut.Frozen
open Stack WMI.GX.Net.Priority
variable {f : Frozen} {m n : Marks} {body es tail : List Event} {v : Node}
variable {xs ys : Seen} {ss : List Seed} {i : Bool} {g : ℕ}

theorem prefix_bisect (h : es <+: body ++ tail) :
    es <+: body ∨ ∃ q, es = body ++ q ∧ q <+: tail := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append body tail) with hp|hp
  · exact .inl hp
  obtain ⟨q,rfl⟩ := hp
  obtain ⟨l,hl⟩ := h
  rw [List.append_assoc,List.append_cancel_left_eq] at hl
  exact .inr ⟨q,rfl,⟨l,hl⟩⟩

theorem Sweep.via (tr : f.Sweep xs m body n) (hp : es <+: body)
    (entered : Event.enter (!i) g ∈ es) :
    Node.source (!i) g ∈ xs ∨ Event.expose i g ∈ es := by
  induction tr generalizing es with
  | nil => cases hp.subset entered
  | skip _ _ ih => exact (ih hp entered).imp_left (List.mem_cons_of_mem _)
  | @hit w ws m u n sub tail _ _ _ ih₁ ih₂ =>
    rw [List.append_assoc] at hp
    rcases prefix_bisect hp with hp | ⟨z,rfl,hz⟩
    · have he := hp.subset entered
      cases w with
      | source j k =>
        simp [opening] at he
        obtain ⟨rfl,rfl⟩ := he
        exact .inl (by simp)
      | target j k => cases j <;> simp [opening] at he <;> split at he <;> simp at he
    rcases List.mem_append.mp entered with he | he
    · cases w with
      | source j k =>
        simp [opening] at he
        obtain ⟨rfl,rfl⟩ := he
        exact .inl (by simp)
      | target j k => cases j <;> simp [opening] at he <;> split at he <;> simp at he
    have prev (u : List Event) (hu : u <+: sub) (hz : u <+: z) (he : Event.enter (!i) g ∈ u) :
        Event.expose i g ∈ opening f.mate w ++ z := by
      rcases ih₁ hu he with hn|hn
      · obtain rfl := child_unique hn
        cases i <;> simp [opening] <;> split <;> simp
      · exact List.mem_append_right _ (hz.subset hn)
    rcases prefix_bisect hz with hp | ⟨q,rfl,hq⟩
    · exact .inr (prev z hp (List.prefix_refl _) he)
    rcases List.mem_append.mp he with he|he
    · exact .inr (prev _ (List.prefix_refl _) (List.prefix_append _ _) he)
    rcases List.prefix_cons_iff.mp hq with rfl|⟨l,rfl,hl⟩
    · cases he
    simp only [List.mem_cons,reduceCtorEq,false_or] at he
    rcases ih₂ hl he with h|h
    · exact .inl (List.mem_cons_of_mem _ h)
    · exact .inr (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ h)))

theorem Roots.via (tr : f.Roots ss m body n) (hp : es <+: body)
    (entered : Event.enter (!i) g ∈ es)
    (h : ∀ a ∈ ss, forget a.2 ≠ .source (!i) g) : Event.expose i g ∈ es := by
  induction tr generalizing es with
  | nil => cases hp.subset entered
  | @next serial v ss m u n sub tail one rest ih =>
    obtain ⟨hv,hs⟩ := List.forall_mem_cons.mp h
    rcases List.prefix_cons_iff.mp hp with rfl|⟨l,rfl,hl⟩
    · cases entered
    simp only [List.mem_cons,reduceCtorEq,false_or] at entered ⊢
    have first (es : List Event) (hp : es <+: sub) (he : Event.enter (!i) g ∈ es) :
        Event.expose i g ∈ es :=
      (one.via hp he).resolve_left (fun h => hv (List.mem_singleton.mp h).symm)
    rcases prefix_bisect hl with h|⟨t,rfl,ht⟩
    · exact first _ h entered
    rcases List.mem_append.mp entered with he|he
    · exact List.mem_append_left _ (first _ (List.prefix_refl _) he)
    · exact List.mem_append_right _ (ih ht he hs)

theorem Plays.exposed (p : f.Plays xs m es ys n) (he : Event.expose i g ∈ es) :
    f.Was n (.target i g) := by
  induction p with
  | nil => cases he
  | cons a tail ih =>
    rcases List.mem_cons.mp he with h|h
    · subst_vars; cases a
      exact Stair.kept tail ((f.was_mark _ _ _).mpr (.inl rfl))
    · exact ih h

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority.Sheet
open WMI.Search WMI.Search.Cut

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ cap : ℕ}
variable [DecidableEq E] [DecidableEq K] (q : Sheet p s x y Δ F₀ F₁)
variable {es : List Event} {st : Seen} {m : Frozen.Marks}

theorem consume (hr : 0 < r) (run : q.phase cap es)
    (play : q.graph.Plays [] ([],[]) es st m) {e : E} {side : Bool}
    (he : Event.enter (!side) (p.tag (.inl e)) ∈ es) :
    q.graph.Was m (.target side (p.tag (.inl e))) := by
  obtain ⟨_,_,tr,hp,_⟩ := doubling_whole q.hp q.ht q.hl q.mask q.cut hr run
  apply play.exposed
  apply tr.via hp he
  rintro ⟨n,v⟩ ha
  obtain ⟨_,_,_,_,rfl⟩ := seed_shape ha
  simp only [forgot]
  intro h
  cases p.inj (Node.source.inj h).2

end WMI.GX.Net.Priority.Sheet

namespace WMI.GX.Layout
variable {L K F : Type} [Field K] {r : ℕ} [DecidableEq F]
variable (v : Layout L F K r)

theorem stored_left (ms : List (Table.Move (Fin r) F)) (j : F)
    (h : ∀ m ∈ ms, j ≠ m.h) : (v.applyLeft ms).free j = v.free j := by
  induction ms generalizing v with
  | nil => rfl
  | cons m ms ih =>
    change ((v.swap m.g m.h).applyLeft ms).free j = _
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),swap_free,
      Function.update_of_ne (h _ (List.mem_cons_self ..))]

theorem stored_right (ms : List (Table.Move F (Fin r))) (j : Fin r)
    (h : ∀ m ∈ ms, j ≠ m.h) : (v.applyRight ms).basic j = v.basic j := by
  induction ms generalizing v with
  | nil => rfl
  | cons m ms ih =>
    change ((v.swap m.h m.g).applyRight ms).basic j = _
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)),swap_basic,
      Function.update_of_ne (h _ (List.mem_cons_self ..))]

end WMI.GX.Layout

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {a b : Stage c F₀ F₁} {cap : ℕ} {es : List Event}

theorem Commit.same_tags (h : a.Commit b cap es) : b.p.tag = a.p.tag := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := h
  rw [hp]
  rfl

theorem Commit.right_slot (h : a.Commit b cap es) (hr : 0 < r) {j : Fin r} {e : E}
    (he : b.q.v₁.basic j = .inl e) (free : b.q.mask true (b.p.tag (.inl e)) = false) :
    a.q.v₁.basic j = .inl e ∧ a.q.mask true (a.p.tag (.inl e)) = false ∧
      Event.enter false (a.p.tag (.inl e)) ∉ es := by
  rw [←he,h.same_tags] at free
  obtain ⟨full,_,ps,_,m,play,_,hz,_,_,_,_,_,_,_,hm,_⟩ := h
  have run := a.exact.mp full
  have front : (a.q.after₁ es).Front (a.q.stream₁ ps) (a.q.lane₁.marks m) :=
    (a.q.begin₁.run play (a.q.admissible₁ hr run)).epoch.1
  rw [hm,hz,physical₁] at free
  have keep : ∀ w ∈ a.q.stream₁ ps, j ≠ w.h := by
    rintro w hw rfl
    rw [front.marks w hw] at free
    contradiction
  rw [hz,Layout.stored_right _ _ _ keep] at he
  change (a.q.mask true (a.p.tag (a.q.v₁.basic j)) ||
    decide (a.q.graph.Was m (.target true (a.p.tag (a.q.v₁.basic j))))) = false at free
  rw [he,Bool.or_eq_false_iff,decide_eq_false_iff_not] at free
  exact ⟨he,free.1,fun enter => free.2 (a.q.consume hr run play (side:=true) enter)⟩

theorem Commit.left_slot (h : a.Commit b cap es) (hr : 0 < r) {j : F₀} {e : E}
    (he : b.q.v₀.free j = .inl e) (free : b.q.mask false (b.p.tag (.inl e)) = false) :
    a.q.v₀.free j = .inl e ∧ a.q.mask false (a.p.tag (.inl e)) = false ∧
      Event.enter true (a.p.tag (.inl e)) ∉ es := by
  rw [←he,h.same_tags] at free
  obtain ⟨full,_,ps,_,m,play,hz,_,_,_,_,_,_,_,_,hm,_⟩ := h
  have run := a.exact.mp full
  have front : (a.q.after₀ es).Front (a.q.stream₀ ps) (a.q.lane₀.marks m) :=
    (a.q.begin₀.run play (a.q.admissible₀ hr run)).epoch.1
  rw [hm,hz,physical₀ a.p a.q.hc₀] at free
  have keep : ∀ w ∈ a.q.stream₀ ps, j ≠ w.h := by
    rintro w hw rfl
    rw [front.marks w hw] at free
    contradiction
  rw [hz,Layout.stored_left _ _ _ keep] at he
  change (a.q.mask false (a.p.tag (a.q.v₀.free j)) ||
    decide (a.q.graph.Was m (.target false (a.p.tag (a.q.v₀.free j))))) = false at free
  rw [he,Bool.or_eq_false_iff,decide_eq_false_iff_not] at free
  exact ⟨he,free.1,fun enter => free.2 (a.q.consume hr run play (side:=false) enter)⟩

end WMI.GX.Net.Priority.Stage

import WMI.GXPlayback

/-!
# Exhaustion of a frozen epoch

A complete unsuccessful search prints a return for every seed. On that
exact return the live table proves darkness; all later edits preserve it.
Hence the current matching is either perfect or admits a strictly positive
Hungarian adjustment. No separating-cut or progress oracle is needed.
-/
namespace WMI.Search.Cut.Frozen

open Stack
variable {f : Frozen} {ss : List Seed} {m n : Marks} {es : List Event}

theorem Roots.keeps (h : f.Roots ss m es n) : f.Extends m n := by
  induction h with
  | nil => exact fun _ h => h
  | next one _ ih => exact fun w hw => ih w (one.keeps w hw)

theorem Roots.done (h : f.Roots ss m es n) : ∀ a ∈ ss, f.Was n (forget a.2) := by
  induction h with
  | nil => simp
  | next one rest ih =>
    rw [List.forall_mem_cons]
    exact ⟨rest.keeps _ (one.done _ (by simp)),ih⟩

theorem Roots.returned (h : f.Roots ss ([],[]) es n) (a : Seed) (ha : a ∈ ss) :
    Event.ret (forget a.2) ∈ es := by
  have hh := h.retCount (forget a.2)
  have hn := h.done a ha
  have hm : ¬ f.Was ([],[]) (forget a.2) := by simp [Was]
  simp only [flag,ite_eq_left hn,ite_eq_right hm,Nat.add_zero] at hh
  exact List.count_pos_iff.mp (by omega)

theorem trim_all (h : ¬∃ e ∈ trim es, cost e = .win) : trim es = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : cost e ≠ .win := fun he => h ⟨e,by simp [trim],he⟩
    rw [trim,ite_eq_right he] at h ⊢
    exact congrArg _ (ih (fun ⟨x,hx,hc⟩ => h ⟨x,List.mem_cons_of_mem _ hx,hc⟩))

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment

variable {S T E K : Type} [Field K] [DecidableEq K] {r : ℕ}
variable {p : Priority E r} {f : Frozen} {b d : Table S T K}
variable [DecidableEq S] [DecidableEq T]

namespace Lane
variable {a : Lane p f b} {s t : Seen} {m n : Frozen.Marks} {es : List Event}
variable {u : S} {top : ℕ}

theorem step_matrix (a : Lane p f b) (top : ℕ) (d : Table S T K) (e : Event) :
    (a.step top d e).a = d.a := by
  cases e <;> try rfl
  case ret v =>
    cases v <;> rw [step] <;> repeat' first | rfl | split

theorem step_dark (a : Lane p f b) (hd : d.Valid) (h : d.Dark u) (hs : a.solo u = true)
    (top : ℕ) (e : Event) : (a.step top d e).Dark u := by
  intro v hv
  rw [Table.Tight,step_matrix,step_src,step_tgt] at hv
  simp only [hs,reduceCtorEq,and_false,ite_false] at hv
  split at hv
  · have hp := (hd _ _ hv.1).1
    simp only [Key.retire] at hv
    omega
  · exact h _ hv

theorem Holds.dark (z : a.Holds s m d top)
    (play : f.Plays s m es t n) (ready : a.Admissible es) (solo : a.solo u = true)
    (h : d.Dark u ∨ Event.ret (.source a.side (a.sg u)) ∈ es) :
    (a.run top d es).Dark u := by
  induction play generalizing d top with
  | nil => exact h.resolve_right (by simp)
  | @cons s t r m j n e es act tail ih =>
    have hx := z.step act (fun g he => ready _ (by simp [he]))
    rw [Lane.run]
    apply ih hx (fun g hg => ready g (List.mem_cons_of_mem _ hg))
    rcases h with hd|hr
    · exact .inl (a.step_dark z.epoch.1.valid hd solo _ _)
    rcases List.mem_cons.mp hr with he|he
    · subst e
      cases act with
      | pop hex =>
        obtain ⟨v,hv,hd,_⟩ := z.pop_source hex
        obtain rfl := a.injS hv
        exact .inl (a.step_dark z.epoch.1.valid hd solo _ _)
    · exact .inr he

end Lane

namespace Sheet
variable {F₀ F₁ : Type}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {Δ : ℕ}
variable [DecidableEq E] (q : Sheet p s x y Δ F₀ F₁)
variable {cap : ℕ} {es : List Event} (hr : 0 < r) (run : q.phase cap es)
variable (miss : ¬∃ e ∈ es, cost e = .win)
include hr run miss

theorem root_return {i k : Fin r} (hi : s.b₀ i = .inr k) :
    Event.ret (.source false (p.tag (.inr k))) ∈ es := by
  obtain ⟨all,n,roots,_,eq⟩ := doubling_whole q.hp q.ht q.hl q.mask q.cut hr run
  have seed : (i.val,q.graph.part (.source false (p.tag (.inr k)))) ∈ p.seeds s q.graph :=
    List.mem_filterMap.mpr ⟨i,by simp,by simp [hi]⟩
  have hr := roots.returned _ seed
  simp only [forgot] at hr
  rw [eq] at miss ⊢
  rw [Frozen.trim_all miss]
  exact hr

variable [DecidableEq F₀] [DecidableEq F₁]

theorem dark {i k : Fin r} (hi : q.v₀.basic i = .inr k) : (q.after₀ es).Dark i := by
  obtain ⟨_,_,play,_⟩ := q.playback hr run
  refine q.begin₀.dark play (q.admissible₀ hr run) ?_ (.inr ?_)
  · change (q.v₀.basic i).isRight = true
    rw [hi]; rfl
  · change Event.ret (.source false (p.tag (q.v₀.basic i))) ∈ es
    rw [hi]
    exact q.root_return hr run miss (by rwa [←q.grid.left])

theorem exhaustion :
    Prices c s (p.editedLeft s es x) (p.editedRight s es y) Δ ∧
    ∀ i k e, s.b₀ i = .inr k → s.A₀ i (.inl e) ≠ 0 →
      p.editedLeft s es x (.inl e) < p.editedLeft s es x (.inr k) := by
  obtain ⟨_,_,_,h₀,_⟩ := q.playback hr run
  have g := q.edit hr run
  have ha : q.v₀.Represents (copyCols D₀ c.q) := by
    rw [Layout.Represents,g.left,g.mat₀]
    exact s.left
  have hh := Layout.exhausted ha g.slot₀ h₀.epoch.1.valid g.key₀ g.free₀
    (fun _ _ hi => q.dark hr run miss hi)
  rw [g.left,g.mat₀] at hh
  exact ⟨q.priced hr run,hh⟩

end Sheet
end WMI.GX.Net.Priority

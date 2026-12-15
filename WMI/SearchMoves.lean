import WMI.SearchComplete

/-!
# Clock read by each actual pivot

Move generation uses epoch-entry priorities; completion occurs only after
the failed edits. The two values coincide on every mate of a live source.
A return cannot reappear on the final stack, since visited marks survive
all returns. A singleton's opposite priority is unchanged as well.
-/
namespace WMI.Search.Cut.Frozen
open WMI.GX.Net.Priority
variable {f : Frozen} {s t : Seen} {es : List Event} {m n : Marks} {v : Node}

theorem Action.keeps {e : Event} (h : f.Action s m e t n) : f.Extends m n := by
  cases h <;> intro v hv <;> first | exact hv | exact (f.was_mark _ _ _).mpr (.inr hv)

theorem Plays.old (h : f.Plays s m es t n) (hv : f.Was m v) (ht : v ∈ t) : v ∈ s := by
  induction h with
  | nil => exact ht
  | cons a _ ih =>
    have he := ih (a.keeps _ hv) ht
    cases a with
    | marker | reject | win => exact he
    | pop => exact List.mem_cons_of_mem _ he
    | enter fresh | expose fresh =>
      rcases List.mem_cons.mp he with h|h
      · subst v; contradiction
      · exact h

theorem Plays.live (h : f.Plays s m es t n) (stair : Stair f s m) (ht : v ∈ t) :
    Event.ret v ∉ es := by
  induction h with
  | nil => simp
  | cons step rest ih =>
    rw [List.mem_cons,not_or]
    refine ⟨?_,ih (stair.step step) ht⟩
    intro he
    subst_vars
    cases step with
    | pop =>
      have hbefore := rest.old (stair.marked _ (List.mem_cons_self ..)) ht
      exact Nat.lt_irrefl _ ((List.pairwise_cons.mp stair.order).1 _ hbefore)

theorem Plays.issued {i : Bool} {g : ℕ} (h : f.Plays s m es t n)
    (ht : Node.source i g ∈ t) : Node.source i g ∈ s ∨ Event.enter i g ∈ es := by
  induction h with
  | nil => exact .inl ht
  | cons a _ ih =>
    rcases ih ht with hs|he
    · cases a <;> simp at hs ⊢ <;> grind
    · exact .inr (List.mem_cons_of_mem _ he)

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {S T E K F₀ F₁ : Type} [Field K] {r : ℕ} {p : Priority E r}
variable {ss : List S} {ts : List T} {sg : S → ℕ} {tg : T → ℕ}
variable {i : Bool} {s : Seen}

theorem projected_source {w : Table.Move S T} (hw : w ∈ p.project i ss ts sg tg s) :
    Node.source i (sg w.g) ∈ s ∧ w.level = p.t (!i) (sg w.g) + 1 := by
  suffices ∀ vs, w ∈ p.moves i ss ts sg tg vs →
      Node.source i (sg w.g) ∈ vs ∧ w.level = p.t (!i) (sg w.g) + 1 by
    exact ⟨List.mem_reverse.mp (this _ hw).1,(this _ hw).2⟩
  intro vs
  induction vs using moves.induct p i ss ts sg tg with
  | case1 j g l h rest he a b hb ha ih =>
    rw [moves]
    simp only [ite_eq_left he,ha,hb]
    intro hn
    rcases List.mem_cons.mp hn with rfl|hm
    · have htag : sg a = g := by simpa using List.find?_some ha
      simp [he.1,htag]
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hm).1),(ih hm).2⟩
  | case2 j g l h rest he bad ih =>
    rw [moves]
    simp only [ite_eq_left he]
    exact fun hm => ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hm).1),(ih hm).2⟩
  | case3 j g l h rest he ih =>
    rw [moves]
    simp only [ite_eq_right he]
    exact fun hm => ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hm).1),(ih hm).2⟩
  | case4 t ht =>
    rw [moves.eq_2 _ _ _ _ _ _ _ ht]
    simp

namespace Sheet
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {state : c.At}
variable {x y : Labels E r} {Δ : ℕ}
variable [DecidableEq E] [DecidableEq K]
variable (q : Sheet p state x y Δ F₀ F₁)
variable {cap : ℕ} {es : List Event} {ps : List Stack.Exchange}
variable (hr : 0 < r) (run : q.phase cap es)
variable (hit : ∃ e ∈ es, cost e = .win) (parsed : Stack.exchanges es = some ps)

include hr run hit parsed

theorem winning_play : ∃ m, q.graph.Plays [] ([],[]) es (Stack.back ps.reverse) m := by
  have done : scheduled q.hp q.ht q.hl q.mask q.cut = some (cap,es) := by
    rw [scheduled_exact]; exact run
  obtain ⟨t,m,play,win,_⟩ := scheduled_play q.hp q.ht q.hl q.mask q.cut hr done
  obtain ⟨ps',he,rfl,_⟩ := win hit
  obtain rfl := Option.some.inj (he.symm.trans parsed)
  exact ⟨_,play⟩

theorem unchanged_mate {g : ℕ} (hs : Node.source i g ∈ Stack.back ps.reverse) :
    (p.editedPriority q.top es).t (!i) g = p.t (!i) g := by
  obtain ⟨_,play⟩ := q.winning_play hr run hit parsed
  have fresh := play.live .nil hs
  have enter := (play.issued hs).resolve_left (by simp)
  have noTarget : Event.ret (.target (!i) g) ∉ es := by
    rcases doubling_enters q.hp q.ht q.hl q.mask q.cut hr run i g enter with
      ⟨rfl,_,k,_,rfl⟩|⟨hm,_⟩
    · exact doubling_no_terminal_ret q.hp q.ht q.hl q.mask q.cut hr run k
    · have h := doubling_pop_iff q.hp q.ht q.hl q.mask q.cut hr run hm
      rw [Bool.not_not] at h
      exact fun he => fresh (h.mpr he)
  have noSource : Event.ret (.source (!i) g) ∉ es := by
    cases i with
    | false =>
      obtain ⟨j,rfl,_⟩ := left_enters q.hp q.ht q.hl q.mask q.cut hr run g enter
      intro h
      obtain ⟨_,he,hf,_⟩ := right_enters q.hp q.ht q.hl q.mask q.cut hr run _
        ((play.ret_enter h).resolve_left (by simp))
      exact hf ⟨j,(p.inj he).symm⟩
    | true =>
      obtain ⟨e,rfl,hf,_⟩ := right_enters q.hp q.ht q.hl q.mask q.cut hr run g enter
      exact no_left_source q.hp q.ht q.hl q.mask q.cut hr run hf
  simp [editedPriority,noTarget,noSource]

theorem move_ok₀ : ∀ m ∈ q.stream₀ ps,
    m.level = (p.editedPriority q.top es).t true (p.tag (q.v₀.basic m.g)) + 1 := by
  intro w hw
  have h := projected_source (p:=p) (i:=false) (s:=Stack.back ps.reverse)
    (ss:=List.finRange r) (ts:=q.fs₀) (sg:=fun i => p.tag (q.v₀.basic i))
    (tg:=fun j => p.tag (q.v₀.free j)) hw
  exact h.2.trans (congrArg (· + 1) (q.unchanged_mate hr run hit parsed h.1).symm)

theorem move_ok₁ : ∀ m ∈ q.stream₁ ps,
    m.level = (p.editedPriority q.top es).t false (p.tag (q.v₁.free m.g)) + 1 := by
  intro w hw
  have h := projected_source (p:=p) (i:=true) (s:=Stack.back ps.reverse)
    (ss:=q.fs₁) (ts:=List.finRange r) (sg:=fun j => p.tag (q.v₁.free j))
    (tg:=fun i => p.tag (q.v₁.basic i)) hw
  exact h.2.trans (congrArg (· + 1) (q.unchanged_mate hr run hit parsed h.1).symm)

end Sheet
end WMI.GX.Net.Priority

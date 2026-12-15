import WMI.GXSheet
import WMI.SearchPriority

/-!
# End-to-end correctness of one successful frozen epoch

Run chronological replay on both orientations, compute both streams of
actual pivot addresses from the final stack, and perform both guarded
replays. The hypotheses refer only to the epoch's input and to the
return code of the executable search. No oracle supplies a plan, a
path, post-edit feasibility, or nonzero pivots.
-/
namespace WMI.GX.Net.Priority.Sheet
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ : ℕ}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable (q : Sheet p s x y Δ F₀ F₁)
variable {cap : ℕ} {es : List Event}
variable (hr : 0 < r) (run : q.phase cap es)
include hr run

theorem edit :
    AtGrids s (p.editedLeft s es x) (p.editedRight s es y) q.v₀ q.v₁ (q.after₀ es) (q.after₁ es) := by
  obtain ⟨_,_,_,h₀,h₁,_⟩ := q.playback hr run
  have avoid := doubling_no_terminal_ret q.hp q.ht q.hl q.mask q.cut hr run
  have once := doubling_once q.hp q.ht q.hl q.mask q.cut hr run
  refine ⟨q.grid.left,q.grid.right,q.grid.mat₀,q.grid.mat₁,
    h₀.epoch.2.matrix.trans q.grid.slot₀,h₁.epoch.2.matrix.trans q.grid.slot₁,?_,?_,?_,?_⟩
  · intro i
    rw [after₀,Lane.run_src _ _ _ _ _ (once _)]
    change (if (q.v₀.basic i).isRight then q.b₀.src i else
      retKey q.top es (.source false (p.tag (q.v₀.basic i))) (q.b₀.src i)).p = _
    have hx := q.grid.key₀ i
    cases hi : q.v₀.basic i with
    | inr k => simpa [editedLeft,hi] using hx
    | inl e =>
      have hm : matched s e := ⟨i,by rwa [←q.grid.left]⟩
      rw [hi] at hx
      simp [editedLeft,node,hm,retKey.price,hx]
  · intro i
    rw [after₁,Lane.run_tgt _ _ _ _ _ (once _),retKey.price,q.grid.key₁]
    change (if Event.ret (.target true (p.tag (q.v₁.basic i))) ∈ es then
      -y (q.v₁.basic i) - 1 else -y (q.v₁.basic i)) = _
    cases hi : q.v₁.basic i with
    | inr k => simp [editedRight,avoid]
    | inl e =>
      have hm : matched s e := matched_right (i:=i) (by rwa [←q.grid.right])
      simp only [editedRight,node,ite_eq_left hm]
      split <;> omega
  · intro j e hj
    rw [after₀,Lane.run_tgt _ _ _ _ _ (once _),retKey.price,q.grid.free₀ j e hj]
    change (if Event.ret (.target false (p.tag (q.v₀.free j))) ∈ es then
      x (.inl e) - 1 else x (.inl e)) = _
    simp [editedLeft,node,left_free q.grid.left hj,hj]
  · intro j e hj
    rw [after₁,Lane.run_src _ _ _ _ _ (once _)]
    change (retKey q.top es (.source true (p.tag (q.v₁.free j))) (q.b₁.src j)).p = _
    rw [retKey.price,q.grid.free₁ j e hj,hj]
    simp only [editedRight,node,ite_eq_right (right_free q.grid.right hj)]
    split <;> omega

theorem priced : Prices c s (p.editedLeft s es x) (p.editedRight s es y) Δ := by
  obtain ⟨_,_,_,h₀,h₁,_⟩ := q.playback hr run
  exact doubling_edited q.hp q.ht q.hl q.mask q.cut hr run (q.edit hr run)
    h₀.epoch.1.valid h₁.epoch.1.valid

omit hr run in
def stream₀ (ps : List Stack.Exchange) :=
  p.projectLeft q.v₀ q.fs₀ (Stack.back ps.reverse).reverse

omit hr run in
def stream₁ (ps : List Stack.Exchange) :=
  p.projectRight q.v₁ q.fs₁ (Stack.back ps.reverse).reverse

theorem success (hit : ∃ e ∈ es, cost e = .win) :
    ∃ ps, Stack.exchanges es = some ps ∧
      let ms₀ := q.stream₀ ps
      let ms₁ := q.stream₁ ps
      let z₀ := q.v₀.applyLeft ms₀
      let z₁ := q.v₁.applyRight ms₁
      let xe := p.editedLeft s es x
      let ye := p.editedRight s es y
      let x' := afterLeft s.b₀ z₀.basic xe
      let y' := afterRight s.b₀ z₀.basic ye
      ∃ u : c.At, ∃ t₀ t₁ m,
        q.graph.Plays [] ([],[]) es (Stack.back ps.reverse) m ∧
        (q.after₀ es).replay false ms₀ = some t₀ ∧
        (q.after₁ es).replay true ms₁ = some t₁ ∧
        AtGrids u x' y' z₀ z₁ t₀ t₁ ∧ t₀.Front [] (q.lane₀.marks m) ∧
        t₁.Front [] (q.lane₁.marks m) ∧
        (∀ j, (q.after₀ es).Dark j → t₀.Dark j) ∧ (∀ j, (q.after₁ es).Dark j → t₁.Dark j) ∧
        u.deficit + 1 = s.deficit ∧ Prices c u x' y' Δ ∧
        ∃ (i z k : Fin r) (ins outs : List E),
          s.b₀ i = .inr z ∧
          Chain s.b₀ s.b₁ i z₀.basic z₁.basic ins outs ∧
          WMI.Cost.Trace.Tight c.w xe ye (.inr z) (.inr k) ins outs ∧
          (Stack.back ps.reverse).reverse.length = ins.length * 4 ∧ outs.length + 1 = ins.length ∧
          total (Sum.elim c.w (fun _ => 0)) u.b₀ - total (Sum.elim c.w (fun _ => 0)) s.b₀ =
            (ins.map c.w).sum - (outs.map c.w).sum := by
  have done : scheduled q.hp q.ht q.hl q.mask q.cut = some (cap,es) := by
    rw [scheduled_exact]
    exact run
  obtain ⟨t,m,play,win,_⟩ := scheduled_play q.hp q.ht q.hl q.mask q.cut hr done
  obtain ⟨ps,parsed,rfl,_⟩ := win hit
  have h₀ := (q.begin₀.run play (q.admissible₀ hr run)).epoch
  have h₁ := (q.begin₁.run play (q.admissible₁ hr run)).epoch
  obtain ⟨u,t₀,t₁,he₀,he₁,hout⟩ := doubling_complete q.grid (q.edit hr run) h₀.2 h₁.2
    q.hc₀ q.hc₁ q.hp (q.priced hr run) q.ht q.hl q.mask q.cut hr run hit parsed h₀.1 h₁.1
  exact ⟨ps,parsed,u,t₀,t₁,m,play,he₀,he₁,hout⟩

end WMI.GX.Net.Priority.Sheet

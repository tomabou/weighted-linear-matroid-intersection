import WMI.SearchRanked
import WMI.GXPlayback

/-!
# Priority validity of the actual two lane programs

The sheet bounds only the old target clocks. This suffices: each ordinary
source has strictly smaller priority than its paired target. No bound
on the historic priority of disappeared singletons is required.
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

omit [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] in
theorem ordinary_bound (i : Bool) (e : E) : p.t i (p.tag (.inl e)) ≤ q.top := by
  by_cases hm : matched s e
  · obtain ⟨j,hj⟩ := (contains_equiv s.aligned e).mp hm
    have h := q.bound₁ j
    rw [q.base₁,q.grid.right,hj] at h
    cases i
    · exact (q.ht.paired e hm).le.trans h
    · exact h
  · obtain ⟨a,ha⟩ := q.v₀.labels.surjective (.inl e)
    cases a with
    | inl j => exact False.elim (hm ⟨j,by rw [←q.grid.left]; exact ha⟩)
    | inr j =>
      change q.v₀.free j = .inl e at ha
      have h := q.bound₀ j
      rw [q.free₀,ha] at h
      cases i
      · exact h
      · exact (q.ht.free e hm).le.trans h

include hr run

theorem ranked :
    Ranked (p.editedPriority q.top es) q.v₀ q.v₁ (q.after₀ es) (q.after₁ es) := by
  have once := doubling_once q.hp q.ht q.hl q.mask q.cut hr run
  constructor
  · intro i
    rw [after₀,Lane.run_src _ _ _ _ _ (once _)]
    change (if (q.v₀.basic i).isRight then q.b₀.src i else
      retKey q.top es (.source false (p.tag (q.v₀.basic i))) (q.b₀.src i)).t =
      (p.editedPriority q.top es).t false (p.tag (q.v₀.basic i))
    have eq := stamp_left_basic q.hp q.ht q.hl q.mask q.cut hr run q.top i
    dsimp only at eq
    rw [apply_ite Key.t,retKey.t,q.base₀,q.grid.left,eq]
  · intro i
    rw [after₁,Lane.run_tgt _ _ _ _ _ (once _),retKey.t,q.base₁]
    change stamp q.top es (.target true (p.tag (q.v₁.basic i))) (p.t true (p.tag (q.v₁.basic i))) =
      (p.editedPriority q.top es).t true (p.tag (q.v₁.basic i))
    rw [q.grid.right]
    exact (stamp_right_basic q.hp q.ht q.hl q.mask q.cut hr run q.top i).symm
  · intro j e hj
    rw [after₀,Lane.run_tgt _ _ _ _ _ (once _),retKey.t,q.free₀]
    change stamp q.top es (.target false (p.tag (q.v₀.free j))) (p.t false (p.tag (q.v₀.free j))) =
      (p.editedPriority q.top es).t false (p.tag (.inl e))
    rw [hj]
    exact (stamp_left_free q.hp q.ht q.hl q.mask q.cut hr run q.top (left_free q.grid.left hj)).symm
  · intro j e hj
    rw [after₁,Lane.run_src _ _ _ _ _ (once _)]
    change (retKey q.top es (.source true (p.tag (q.v₁.free j))) (q.b₁.src j)).t =
      (p.editedPriority q.top es).t true (p.tag (.inl e))
    rw [retKey.t,q.free₁ j e hj,hj]
    exact (stamp_right_free q.hp q.ht q.hl q.mask q.cut hr run q.top (right_free q.grid.right hj)).symm

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem ordinary_time (i : Bool) (e : E)
    (old : p.t (!i) (p.tag (.inl e)) < p.t i (p.tag (.inl e))) :
    let g := p.tag (.inl e)
    stamp q.top es (.source (!i) g) (p.t (!i) g) <
    stamp q.top es (.target i g) (p.t i g) := by
  intro g
  by_cases he : Event.ret (.source (!i) g) ∈ es
  · have hm : q.graph.mate i g = true := by
      rcases timed_source q.hp q.ht q.hl q.mask q.cut hr run he with ⟨_,_,j,_,hj⟩|⟨h,_⟩
      · cases p.inj hj
      · rwa [Bool.not_not] at h
    have htarg := (doubling_pop_iff q.hp q.ht q.hl q.mask q.cut hr run hm).mp he
    have t := return_times q.hp q.ht q.hl q.mask q.cut hr run hm he
    rw [stamp,stamp,ite_eq_left he,ite_eq_left htarg]
    omega
  · have hb : p.t (!i) g < p.t i g := old
    have hx : p.t i g ≤ q.top := q.ordinary_bound i e
    rw [stamp,stamp,ite_eq_right he]
    split <;> omega

theorem edited_valid :
    (p.editedPriority q.top es).Valid s (p.editedLeft s es x) (p.editedRight s es y) := by
  obtain ⟨_,_,_,h₀,h₁,_⟩ := q.playback hr run
  refine Ranked.valid (q.edit hr run) h₀.epoch.1.valid h₁.epoch.1.valid (q.ranked hr run) ?_ ?_
  · intro e hm
    have hi := q.ordinary_time hr run true e (q.ht.paired e hm)
    obtain ⟨j,hrt⟩ := (contains_equiv s.aligned e).mp hm
    obtain ⟨i,hlft⟩ := hm
    have h₁ := stamp_left_basic q.hp q.ht q.hl q.mask q.cut hr run q.top i
    have h₂ := stamp_right_basic q.hp q.ht q.hl q.mask q.cut hr run q.top j
    simp only [hlft,hrt,Sum.isRight,Bool.false_eq_true,ite_false] at h₁ h₂
    change (p.editedPriority q.top es).t false (p.tag (.inl e)) <
      (p.editedPriority q.top es).t true (p.tag (.inl e))
    rw [h₁,h₂]
    exact hi
  · intro e hm
    have hi := q.ordinary_time hr run false e (q.ht.free e hm)
    have h₁ := stamp_right_free q.hp q.ht q.hl q.mask q.cut hr run q.top hm
    have h₂ := stamp_left_free q.hp q.ht q.hl q.mask q.cut hr run q.top hm
    dsimp only at h₁ h₂
    change (p.editedPriority q.top es).t true (p.tag (.inl e)) <
      (p.editedPriority q.top es).t false (p.tag (.inl e))
    rw [h₁,h₂]
    exact hi

end WMI.GX.Net.Priority.Sheet

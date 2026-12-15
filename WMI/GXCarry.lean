import WMI.GXClock
import WMI.SearchComplete

/-!
# Flags carried from failed calls to the permutation update

Every ordinary pair has one target at epoch entry. If the source is
edited after failures then the old target has been consumed. All left
shadow columns are masked. Real target exposure is proved from the
actual return stack, including calls that were popped before the win.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment
variable {f : Frozen} {s₀ s₁ : Seen} {m n : Frozen.Marks} {v : Node} {es : List Event}

theorem Stair.kept (h : f.Plays s₀ m es s₁ n) (hv : f.Was m v) : f.Was n v := by
  induction h with
  | nil => exact hv
  | cons a _ ih =>
    apply ih
    cases a <;> first | exact hv | exact (f.was_mark _ _ _).mpr (.inr hv)

theorem Stair.returned (z : Stair f s₀ m) (h : f.Plays s₀ m es s₁ n)
    (hv : Event.ret v ∈ es) : f.Was n v := by
  induction h with
  | nil => cases hv
  | cons a h ih =>
    rcases List.mem_cons.mp hv with he|he
    · subst_vars
      cases a
      exact Stair.kept h (z.marked _ (by simp))
    · exact ih (z.step a) he

namespace Sheet

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ : ℕ}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable (q : Sheet p s x y Δ F₀ F₁)

def blocked (es : List Event) (side : Bool) : E ⊕ Fin r → Prop
  | .inl e =>
    let i := decide (matched s e)
    q.mask i (p.tag (.inl e)) = true ∨ Event.ret (.target i (p.tag (.inl e))) ∈ es
  | .inr k => side = false ∧ ¬∃ i, s.b₀ i = .inr k

def clock₀ (es : List Event) (d : Table (Fin r) F₀ K) (used : F₀ → Bool)
    (z : Layout (E ⊕ Fin r) F₀ K r) : Prop :=
  z.leftTags.Clock d used (fun _ => True) (fun a => ∃ i, s.b₀ i = a)
    (q.blocked es false) (fun a => (p.editedPriority q.top es).t false (p.tag a))
    (fun a => (p.editedPriority q.top es).t true (p.tag a) + 1)

def clock₁ (es : List Event) (d : Table F₁ (Fin r) K) (used : Fin r → Bool)
    (z : Layout (E ⊕ Fin r) F₁ K r) : Prop :=
  z.rightTags.Clock d used q.v₁.watch (fun a => ¬∃ i, s.b₁ i = a)
    (q.blocked es true) (fun a => (p.editedPriority q.top es).t true (p.tag a))
    (fun a => (p.editedPriority q.top es).t false (p.tag a) + 1)

variable {cap : ℕ} (hr : 0 < r) (run : q.phase cap es)
include hr run

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem no_shadow (k : Fin r) : Event.ret (.target false (p.tag (.inr k))) ∉ es := by
  intro h
  obtain ⟨_,_,play,_⟩ := doubling_play q.hp q.ht q.hl q.mask q.cut hr run
  obtain ⟨a,ha⟩ := (play.ret_target h).resolve_left (by simp)
  obtain ⟨_,_,e,_,he,_⟩ := (row_left q.hp q.ht q.hl q.mask q.cut _ _).mp ha
  cases p.inj he

theorem left_ticks (j : F₀) : ((q.after₀ es).tgt j).t =
    (p.editedPriority q.top es).t false (p.tag (q.v₀.free j)) := by
  cases he : q.v₀.free j with
  | inl e => exact (q.ranked hr run).free₀ j e he
  | inr k =>
    have once := doubling_once q.hp q.ht q.hl q.mask q.cut hr run
    rw [after₀,Lane.run_tgt _ _ _ _ _ (once _),retKey.t,q.free₀]
    change stamp q.top es (.target false (p.tag (q.v₀.free j))) _ = _
    rw [he]
    have h : ∃ j, p.tag (.inr j) = p.tag (.inr k) := ⟨k,rfl⟩
    simp [stamp,q.no_shadow hr run,editedPriority,h]

omit [DecidableEq F₁] in
theorem left_active (i : Fin r) (hn : ¬q.blocked es false (q.v₀.basic i)) :
    ((q.after₀ es).src i).edited = false := by
  have once := doubling_once q.hp q.ht q.hl q.mask q.cut hr run
  rw [after₀,Lane.run_src _ _ _ _ _ (once _)]
  change (if (q.v₀.basic i).isRight then q.b₀.src i else
      retKey q.top es (.source false (p.tag (q.v₀.basic i))) (q.b₀.src i)).edited = _
  cases he : q.v₀.basic i with
  | inr k => exact q.root i k he
  | inl e =>
    have hm : matched s e := ⟨i,by rwa [←q.grid.left]⟩
    have iff := doubling_pop_iff q.hp q.ht q.hl q.mask q.cut hr run
      (mate_back q.hp q.ht q.hl q.mask q.cut hm)
    simp only [Bool.not_true] at iff
    simp [he,blocked,hm] at hn
    simp [retKey,iff,hn.2,q.left i e he hn.1]

omit [DecidableEq F₀] in
theorem right_active (j : F₁) (e : E) (he : q.v₁.free j = .inl e)
    (hn : ¬q.blocked es true (.inl e)) :
    ((q.after₁ es).src j).edited = false := by
  have once := doubling_once q.hp q.ht q.hl q.mask q.cut hr run
  rw [after₁,Lane.run_src _ _ _ _ _ (once _)]
  change (retKey q.top es (.source true (p.tag (q.v₁.free j))) (q.b₁.src j)).edited = _
  have hm := right_free q.grid.right he
  simp [blocked,hm] at hn
  have hne : Event.ret (.source true (p.tag (.inl e))) ∉ es := by
    intro h
    rcases timed_source q.hp q.ht q.hl q.mask q.cut hr run h with ⟨h,_⟩|⟨ht,_⟩
    · contradiction
    · exact hn.2 ((doubling_pop_iff q.hp q.ht q.hl q.mask q.cut hr run ht).mp h)
  simp [he,retKey,hne,q.right j e he hn.1]

variable (play : q.graph.Plays [] ([],[]) es s₁ m)
include play

theorem carried₀ : q.clock₀ es (q.after₀ es) (q.lane₀.marks m) q.v₀ := by
  have hx (j : F₀) : ¬∃ i, s.b₀ i = q.v₀.free j := by
    rintro ⟨i,hi⟩
    rw [←q.grid.left] at hi
    exact q.v₀.disjoint _ _ hi
  refine ⟨fun i _ => (q.ranked hr run).key₀ i,fun i _ => q.left_active hr run i,
    fun j _ => ⟨fun h => False.elim (hx j h),fun _ => q.left_ticks hr run j⟩,?_,
    fun j h => False.elim (hx j h)⟩
  intro j hj
  have h : q.blocked es false (q.v₀.free j) := hj.resolve_left (hx j)
  change (q.mask false (p.tag (q.v₀.free j)) ||
    decide (q.graph.Was m (.target false (p.tag (q.v₀.free j))))) = true
  cases he : q.v₀.free j with
  | inr k =>
    have hh := q.shadow j k he
    rw [he] at hh
    simp [hh]
  | inl e =>
    have hf := left_free q.grid.left he
    simp [he,blocked,hf] at h
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact h.imp_right (Stair.nil.returned play)

theorem carried₁ : q.clock₁ es (q.after₁ es) (q.lane₁.marks m) q.v₁ := by
  have hx (i : Fin r) : ∃ j, s.b₁ j = q.v₁.basic i := ⟨i,by rw [q.grid.right]⟩
  refine ⟨?_,?_,fun i _ => ⟨fun h => False.elim (h (hx i)),
    fun _ => (q.ranked hr run).key₁ i⟩,?_,fun i h => False.elim (h (hx i))⟩
  · intro j hw
    obtain ⟨e,he⟩ := Layout.free_ordinary (v:=q.v₁) (j:=j) hw
    change _ = (p.editedPriority q.top es).t true (p.tag (q.v₁.free j))
    rw [he]
    exact (q.ranked hr run).free₁ j e he
  · intro j hw
    obtain ⟨e,he⟩ := Layout.free_ordinary (v:=q.v₁) (j:=j) hw
    change ¬q.blocked es true (q.v₁.free j) → _
    rw [he]
    exact q.right_active hr run j e he
  · intro i hi
    have h : q.blocked es true (q.v₁.basic i) := hi.resolve_left (not_not.mpr (hx i))
    change (q.mask true (p.tag (q.v₁.basic i)) ||
      decide (q.graph.Was m (.target true (p.tag (q.v₁.basic i))))) = true
    cases he : q.v₁.basic i with
    | inr k => simp [he,blocked] at h
    | inl e =>
      have hm : matched s e := matched_right (i:=i) (by rwa [←q.grid.right])
      simp [he,blocked,hm] at h
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact h.imp_right (Stair.nil.returned play)

end Sheet
end WMI.GX.Net.Priority

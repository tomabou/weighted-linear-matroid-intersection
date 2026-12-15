import WMI.GXEditKeys

/-!
# Permanent tag order and the two physical words of a pair

The numerical tag of an ordinary label is its index in the original
label list. The next r tags name the singletons. This is a stronger
statement than a range bound, and is inherited by every receipt.
-/
namespace WMI.GX.Net.Physical.Book.Link.Edit
open WMI.RAM WMI.Search WMI.GX.Net.Priority

variable {E K F₀ F₁ : Type} [Field K] {r n b a j cap : ℕ} {es : List Event}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable {u z : Stage c F₀ F₁} {p : Priority E r} {ls : List E} {v : V E r}

def Aligned (p : Priority E r) (ls : List E) :=
  ∀ j z, (p.allTags ls)[j]? = some z → p.tag z=j

theorem pair_at {xs : List (E ⊕ Fin r)}
    (h : (xs.flatMap fun t => [(false,t),(true,t)])[j]? = some v) :
    ∃ i, xs[i]? = some v.2 ∧ recordId v.1 i = j := by
  induction xs generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.flatMap_cons] at h
    cases j with
    | zero =>
      change some (false,x) = some v at h
      obtain rfl := Option.some.inj h
      exact ⟨0,rfl,rfl⟩
    | succ j =>
      cases j with
      | zero =>
        change some (true,x) = some v at h
        obtain rfl := Option.some.inj h
        exact ⟨0,rfl,rfl⟩
      | succ j =>
        obtain ⟨i,hi,he⟩ := ih (j:=j) h
        refine ⟨i+1,hi,?_⟩
        unfold recordId at *
        omega

theorem Aligned.loc (h : Aligned p ls) (hv : (ordered p ls)[j]? = some v) :
    recordId v.1 (p.tag v.2) = j := by
  obtain ⟨i,hi,he⟩ := pair_at hv
  rw [h i _ hi,he]

theorem Aligned.exists_at (h : Aligned p ls) (hl : ∀ e, e ∈ ls) (v : V E r) :
    (ordered p ls)[recordId v.1 (p.tag v.2)]? = some v := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (all p hl v)
  rw [h.loc hi,hi]

theorem Aligned.normal (h : Aligned u.p u.q.labels) : u.NormalTags := by
  constructor
  · intro e
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (u.q.hl e)
    have lt : i < u.q.labels.length := by
      by_contra! hh;rw [List.getElem?_eq_none hh] at hi;contradiction
    rw [h i _ (by rw [allTags,List.getElem?_append_left (by simpa using lt),
      List.getElem?_map,hi];rfl)]
    exact lt
  · intro j
    apply h
    rw [allTags,List.getElem?_append_right (by simp),List.length_map,
      Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem (by simp),
      List.getElem_finRange]
    rfl

variable [DecidableEq E]
theorem aligned_first (r : ℕ) (hl : ∀ e, e ∈ ls) (nd : ls.Nodup) :
    Aligned (first r hl) ls := by
  intro i z hi
  rw [allTags] at hi
  by_cases h : i < ls.length
  · rw [List.getElem?_append_left (by simpa using h),List.getElem?_map,
      List.getElem?_eq_getElem h,Option.map_some,Option.some.injEq] at hi
    subst z
    exact nd.idxOf_getElem _ _
  · rw [List.getElem?_append_right (by simp;omega),List.length_map,List.getElem?_map] at hi
    have bound : i-ls.length < (List.finRange r).length := by
      by_contra! hn;rw [List.getElem?_eq_none hn] at hi;contradiction
    rw [List.getElem?_eq_getElem bound,List.getElem_finRange,Option.map_some,Option.some.injEq] at hi
    subst z
    change ls.length + (i-ls.length) = _
    omega

variable [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
theorem Aligned.commit (h : Aligned u.p u.q.labels) (step : u.Commit z cap es) :
    Aligned z.p z.q.labels := by
  have ht := step.same_tags
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hl,_⟩ := step
  rw [hl]
  intro i x hi
  rw [ht]
  exact h _ _ hi

variable [Fintype E]
omit [DecidableEq F₀] [DecidableEq F₁] in
theorem Aligned.restart (h : Aligned u.p u.q.labels) (step : u.Restart z cap es) :
    Aligned z.p z.q.labels := by
  have hl := step.effects.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := step
  rw [hl,hp]
  exact h

theorem Aligned.journey {tape : List (Stage c F₀ F₁ × ℕ × List Event)} (h : Aligned u.p u.q.labels)
    (run : u.Journey tape z) : Aligned z.p z.q.labels ∧ ∀ x ∈ tape, Aligned x.1.p x.1.q.labels := by
  induction run with
  | finish => exact ⟨h,by simp⟩
  | direct step _ ih =>
    obtain ⟨last,all⟩ := ih (h.commit step)
    exact ⟨last,List.forall_mem_cons.mpr ⟨h,all⟩⟩
  | adjust miss step _ ih =>
    have h' := h.restart miss
    obtain ⟨last,all⟩ := ih (h'.commit step)
    exact ⟨last,List.forall_mem_cons.mpr ⟨h,List.forall_mem_cons.mpr ⟨h',all⟩⟩⟩

end WMI.GX.Net.Physical.Book.Link.Edit

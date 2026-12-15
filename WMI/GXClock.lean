import WMI.GXSheet

/-!
# Transport of priority levels and the mate/consumption relation

During the concrete swaps, a target which was originally a source
is retired and spent. A new source is an unedited former target.
An old edited source may survive only if its mate had already been
consumed. These three facts allow re-entry at the next epoch without
resetting either side's target mask.
-/
namespace WMI.GX.Tags

variable {S T E K : Type} [Field K]
variable {d d' : Table S T K} {u : Tags S T E}
variable {watch orig blocked : E → Prop} {old promote : E → ℕ} {used : T → Bool}

structure Clock (u : Tags S T E) (d : Table S T K) (used : T → Bool)
    (watch orig blocked : E → Prop) (old promote : E → ℕ) : Prop where
  source : ∀ i, watch (u.src i) → (d.src i).t = old (u.src i)
  active : ∀ i, watch (u.src i) → ¬blocked (u.src i) → (d.src i).edited = false
  target : ∀ j, watch (u.tgt j) →
    (orig (u.tgt j) → (d.tgt j).t = promote (u.tgt j)) ∧
    (¬orig (u.tgt j) → (d.tgt j).t = old (u.tgt j))
  spent : ∀ j, (orig (u.tgt j) ∨ blocked (u.tgt j)) → used j = true
  retired : ∀ j, orig (u.tgt j) → (d.tgt j).edited = true

variable [DecidableEq S] [DecidableEq T]

theorem Clock.swap (h : u.Clock d used watch orig blocked old promote)
    {m : Table.Move S T} (hd : d.Valid) (hp : d.Chosen m.g m.h)
    (hs : orig (u.src m.g)) (hc : m.level = promote (u.src m.g))
    (hm : used m.h = true) (right : Bool) :
    (u.swap m).Clock (d.flip right m.g m.h m.level) used watch orig blocked old promote := by
  have he := ((hd _ _ hp.tight.1).2 hp.tight.2).2 hp.live
  have ht : ¬orig (u.tgt m.h) := by
    intro hu
    rw [h.retired _ hu] at he
    cases he
  constructor
  · intro i
    by_cases hi : i = m.g
    · subst i
      simp only [Tags.swap,Table.flip,Function.update_self]
      exact fun hw => (h.target _ hw).2 ht
    · simp only [Tags.swap,Table.flip,Function.update_of_ne hi]
      exact h.source i
  · intro i
    by_cases hi : i = m.g
    · subst i
      simp only [Tags.swap,Table.flip,Function.update_self]
      exact fun _ _ => he
    · simp only [Tags.swap,Table.flip,Function.update_of_ne hi]
      exact h.active i
  · intro j
    by_cases hj : j = m.h
    · subst j
      simp only [Tags.swap,Table.flip,Function.update_self,Key.retire]
      exact fun _ => ⟨fun _ => hc,fun hn => False.elim (hn hs)⟩
    · simp only [Tags.swap,Table.flip,Function.update_of_ne hj]
      exact h.target j
  · intro j
    by_cases hj : j = m.h
    · subst j; exact fun _ => hm
    · simp only [Tags.swap,Function.update_of_ne hj]
      exact h.spent j
  · intro j
    by_cases hj : j = m.h
    · simp [Tags.swap,Table.flip,hj,Key.retire]
    · simp only [Tags.swap,Table.flip,Function.update_of_ne hj]
      exact h.retired j

theorem Clock.replay [DecidableEq K] {ms : List (Table.Move S T)} {right : Bool}
    (h : u.Clock d used watch orig blocked old promote) (hf : d.Front ms used)
    (hs : ∀ m ∈ ms, orig (u.src m.g)) (hc : ∀ m ∈ ms, m.level = promote (u.src m.g))
    (hr : d.replay right ms = some d') :
    (u.run ms).Clock d' used watch orig blocked old promote := by
  induction ms generalizing u d with
  | nil => rw [Table.replay,Option.some.injEq] at hr; subst d'; exact h
  | cons m ms ih =>
    have h₀ := hf.plan.1 m (by simp)
    have h₁ := h.swap hf.valid h₀ (hs m (by simp)) (hc m (by simp)) (hf.marks m (by simp)) right
    have hne (q : Table.Move S T) (hq : q ∈ ms) : q.g ≠ m.g := by
      have ht := (List.pairwise_cons.mp hf.plan.2).1 q hq
      have hmax := ((hf.valid _ _ h₀.tight.1).2 h₀.tight.2).1
      intro he; rw [he] at ht; omega
    rw [Table.replay, ite_eq_right (not_or.mpr ⟨h₀.tight.1,not_not.mpr h₀.tight.2⟩)] at hr
    refine ih h₁ (hf.tail right) ?_ ?_ hr
    · intro q hq
      simp only [Tags.swap,Function.update_of_ne (hne q hq)]
      exact hs q (List.mem_cons_of_mem _ hq)
    · intro q hq
      simp only [Tags.swap,Function.update_of_ne (hne q hq)]
      exact hc q (List.mem_cons_of_mem _ hq)

end WMI.GX.Tags

import WMI.GXLayout

/-!
# Matching through an alternating augmentation

A hop is two consecutive exchanges: insert the same ordinary label
on both sides, displacing the right basic label to be used as the next
left source. At an intermediate point there is one open slot, paired
temporarily with the right singleton previously aligned with the root.
The path rotates the alignment permutation; it need not close at that
particular right singleton.
-/

namespace WMI.GX.Augment

variable {E : Type} {r : ℕ}

abbrev Slots (E : Type) (r : ℕ) := Fin r → E ⊕ Fin r

def Open (L R : Slots E r) (ρ : Equiv.Perm (Fin r)) (i : Fin r) : Prop :=
  (∃ k, R (ρ i) = .inr k) ∧ ∀ t, t ≠ i → Aligned (L t) (R (ρ t))

def turn (ρ : Equiv.Perm (Fin r)) (i j : Fin r) :=
  (Equiv.swap i (ρ.symm j)).trans ρ

variable {L R L' R' : Slots E r} {ρ : Equiv.Perm (Fin r)} {i j z : Fin r}

theorem start (h : ∀ t, Aligned (L t) (R (ρ t))) (hs : L i = .inr z) :
    Open L R ρ i := by
  refine ⟨?_,fun t _ => h t⟩
  have hi := h i
  rw [hs] at hi
  generalize R (ρ i) = a at hi ⊢
  cases hi
  exact ⟨_,rfl⟩

theorem turn_here (ρ : Equiv.Perm (Fin r)) (i j : Fin r) : turn ρ i j i = j := by
  simp [turn]

theorem turn_next (ρ : Equiv.Perm (Fin r)) (i j : Fin r) :
    turn ρ i j (ρ.symm j) = ρ i := by simp [turn]

theorem turn_away {t : Fin r} (hi : t ≠ i) (hj : t ≠ ρ.symm j) :
    turn ρ i j t = ρ t := by
  simp [turn,Equiv.swap_apply_def,hi,hj]

theorem Open.fixed (h : Open L R ρ i) (e : E) (j t : Fin r) (ht : t ≠ ρ.symm j) :
    Aligned (Function.update L i (.inl e) t) (Function.update R j (.inl e) (turn ρ i j t)) := by
  by_cases hi : t = i
  · subst t
    rw [Function.update_self, turn_here, Function.update_self]
    exact .pair e
  · have hne : ρ t ≠ j := fun he => ht ((ρ.eq_symm_apply).mpr he)
    rw [Function.update_of_ne hi, turn_away hi ht, Function.update_of_ne hne]
    exact h.2 t hi

theorem Open.next (h : Open L R ρ i) (e : E) (hj : j ≠ ρ i) :
    Open (Function.update L i (.inl e)) (Function.update R j (.inl e))
      (turn ρ i j) (ρ.symm j) := by
  refine ⟨?_, h.fixed e j⟩
  rw [turn_next, Function.update_of_ne (Ne.symm hj)]
  exact h.1

theorem Open.finish (h : Open L R ρ i) (e : E) (hterm : R j = .inr z) (t : Fin r) :
    Aligned (Function.update L i (.inl e) t) (Function.update R j (.inl e) (turn ρ i j t)) := by
  by_cases ht : t = ρ.symm j
  · subst t
    by_cases hi : ρ.symm j = i
    · rw [hi,turn_here,Function.update_self,Function.update_self]
      exact .pair e
    · have hn : ρ i ≠ j := by
        intro he
        apply hi
        rw [← he,Equiv.symm_apply_apply]
      have hs := h.2 _ hi
      obtain ⟨k,hk⟩ := h.1
      rw [Equiv.apply_symm_apply,hterm] at hs
      rw [turn_next,Function.update_of_ne hi,Function.update_of_ne hn,hk]
      generalize L (ρ.symm j) = a at hs ⊢
      cases hs
      exact .single _ _
  · exact h.fixed _ _ _ ht

theorem Open.depart (h : Open L R ρ i) (hinj : Function.Injective L)
    {a : E} (hl : L z = .inl a) (hr : R j = .inl a) :
    j ≠ ρ i ∧ z = ρ.symm j := by
  have hn : j ≠ ρ i := by
    obtain ⟨k,hk⟩ := h.1
    intro he
    rw [he,hk] at hr
    cases hr
  have hne : ρ.symm j ≠ i := by
    intro he
    apply hn
    rw [← he,Equiv.apply_symm_apply]
  have hs := h.2 _ hne
  rw [Equiv.apply_symm_apply,hr] at hs
  refine ⟨hn,hinj ?_⟩
  rw [hl]
  generalize L (ρ.symm j) = b at hs ⊢
  cases hs
  rfl

theorem update_injective {a : E} (hi : Function.Injective L) (hf : ∀ k, L k ≠ .inl a)
    (i : Fin r) : Function.Injective (Function.update L i (.inl a)) := by
  intro k t h
  by_cases hk : k = i
  · subst k
    by_cases ht : t = i
    · exact ht.symm
    · rw [Function.update_self, Function.update_of_ne ht] at h
      exact False.elim (hf _ h.symm)
  · rw [Function.update_of_ne hk] at h
    by_cases ht : t = i
    · subst t; rw [Function.update_self] at h; exact False.elim (hf _ h)
    · rw [Function.update_of_ne ht] at h; exact hi h

/-- The two paths are coupled by label equality, not a guessed slot
permutation. Each entering label must be free when the hop executes. -/
inductive Chain :
    Slots E r → Slots E r → Fin r → Slots E r → Slots E r → List E → List E → Prop
  | close {L R : Slots E r} {i j k : Fin r} {a : E}
      (terminal : R j = .inr k) :
      Chain L R i (Function.update L i (.inl a)) (Function.update R j (.inl a)) [a] []
  | more {L R L' R' : Slots E r} {i j k : Fin r} {a b : E} {ins outs : List E}
      (free : ∀ u, L u ≠ .inl a)
      (leaves : R j = .inl b) (next : L k = .inl b) (other : k ≠ i)
      (tail : Chain (Function.update L i (.inl a)) (Function.update R j (.inl a)) k
        L' R' ins outs) :
      Chain L R i L' R' (a::ins) (b::outs)

variable {ins outs : List E}

theorem Chain.align (p : Chain L R i L' R' ins outs)
    (hinj : Function.Injective L) (h : Open L R ρ i) :
    ∃ σ : Equiv.Perm (Fin r), ∀ t, Aligned (L' t) (R' (σ t)) := by
  induction p generalizing ρ with
  | @close L R i j k a ht => exact ⟨turn ρ i j, h.finish a ht⟩
  | @more L R L' R' i j k a b ins outs hf hl hn _ _ ih =>
    obtain ⟨hj,rfl⟩ := h.depart hinj hn hl
    exact ih (update_injective hinj hf i) (h.next a hj)

theorem change (w : E ⊕ Fin r → ℤ) (L : Slots E r) (i : Fin r) (a : E) :
    total w (Function.update L i (.inl a)) - total w L = w (.inl a) - w (L i) := by
  rw [total,total,← Finset.sum_sub_distrib]
  have hx (t : Fin r) : w (Function.update L i (.inl a) t) - w (L t) =
      if t = i then w (.inl a) - w (L t) else 0 := by
    by_cases ht : t = i
    · simp [ht]
    · simp [ht]
  simp only [hx, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem Chain.balance (p : Chain L R i L' R' ins outs) (w : E ⊕ Fin r → ℤ) :
    total w L' - total w L =
      (ins.map (w ∘ Sum.inl)).sum - (outs.map (w ∘ Sum.inl)).sum - w (L i) := by
  induction p with
  | close => simp [change]
  | @more L R L' R' i j k a b ins outs hf hl hn hne tail ih =>
    rw [Function.update_of_ne hne,hn] at ih
    have := change w L i a
    simp only [List.map_cons,List.sum_cons,Function.comp_apply]
    omega

theorem Chain.weight (p : Chain L R i L' R' ins outs) (hs : L i = .inr z) (w : E → ℤ) :
    total (Sum.elim w (fun _ => 0)) L' - total (Sum.elim w (fun _ => 0)) L =
      (ins.map w).sum - (outs.map w).sum := by
  have he : (Sum.elim w (fun _ : Fin r => 0)) ∘ Sum.inl = w := by funext t; rfl
  simpa only [he,hs,Sum.elim_inr,sub_zero] using p.balance (Sum.elim w (fun _ => 0))

theorem Chain.deficit (p : Chain L R i L' R' ins outs) (hs : L i = .inr z) :
    (∑ t, singleFlag (L' t)) + 1 = ∑ t, singleFlag (L t) := by
  have hb := p.balance (fun a => (singleFlag a : ℤ))
  have hz (ls : List E) : (ls.map (fun e => (singleFlag (r := r) (.inl e) : ℤ))).sum = 0 := by
    induction ls <;> simp_all [singleFlag]
  rw [hs] at hb
  change total (fun a => (singleFlag a : ℤ)) L' - total (fun a => (singleFlag a : ℤ)) L =
    (ins.map (fun e => (singleFlag (r := r) (.inl e) : ℤ))).sum -
      (outs.map (fun e => (singleFlag (r := r) (.inl e) : ℤ))).sum - 1 at hb
  rw [hz,hz] at hb
  simp only [total, ← Nat.cast_sum] at hb
  omega

end WMI.GX.Augment


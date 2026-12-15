import WMI.GXHungarian

/-!
# In-place finite distance sweeps

A saturated initial vector gives each nonroot the sentinel as a virtual
initial cost. All labels have path witnesses, including labels at the
sentinel. No simplicity assumption on a shortest path is needed: every
unfinished sweep settles at least one previously unsettled vertex.
-/
namespace WMI.GX.Dist

variable {V : Type}

structure Edge (V : Type) where
  src : V
  dst : V
  len : ℕ

inductive Path (a : V → ℕ) (es : List (Edge V)) : V → ℕ → Prop
  | init (v : V) : Path a es v (a v)
  | step {v : V} {k : ℕ} (e : Edge V) (hm : e ∈ es) (hs : e.src = v) (h : Path a es v k) :
      Path a es e.dst (k + e.len)

def Sound (a : V → ℕ) (es : List (Edge V)) (d : V → ℕ) : Prop :=
  ∀ v, Path a es v (d v)

def Settled (a : V → ℕ) (es : List (Edge V)) (d : V → ℕ) (v : V) : Prop :=
  ∀ k, Path a es v k → d v ≤ k

def Minimum (a : V → ℕ) (es : List (Edge V)) (d : V → ℕ) : Prop :=
  Sound a es d ∧ ∀ v, Settled a es d v

variable {a d d' : V → ℕ} {es fs : List (Edge V)}

theorem progress {v : V} {k : ℕ}
    (h : Path a es v k) (hmin : ∀ j, Path a es v j → k ≤ j)
    (hbad : ¬ Settled a es d v) (hinit : ∀ u, d u ≤ a u)
    (hpass : ∀ e ∈ es, d' e.dst ≤ d e.src + e.len) :
    ∃ u, ¬ Settled a es d u ∧ Settled a es d' u := by
  induction h with
  | init v => exact False.elim (hbad fun j hj => (hinit v).trans (hmin j hj))
  | @step v k e hm hs h ih =>
    by_cases hgood : Settled a es d v
    · refine ⟨e.dst, hbad, fun j hj => ?_⟩
      have h₁ := hpass e hm
      rw [hs] at h₁
      exact h₁.trans ((Nat.add_le_add_right (hgood _ h) _).trans (hmin j hj))
    · apply ih _ hgood
      intro i hi
      exact Nat.le_of_add_le_add_right (hmin _ (.step e hm hs hi))

theorem some_progress (hbad : ¬ ∀ v, Settled a es d v) (hinit : ∀ u, d u ≤ a u)
    (hpass : ∀ e ∈ es, d' e.dst ≤ d e.src + e.len) :
    ∃ u, ¬ Settled a es d u ∧ Settled a es d' u := by
  classical
  obtain ⟨v,hv⟩ := not_forall.mp hbad
  have hpath : ∃ k, Path a es v k := ⟨a v, .init v⟩
  exact progress (Nat.find_spec hpath) (fun _ h => Nat.find_min' hpath h) hv hinit hpass

variable [DecidableEq V]

def relax (d : V → ℕ) (e : Edge V) : V → ℕ :=
  Function.update d e.dst (min (d e.dst) (d e.src + e.len))

def sweep (es : List (Edge V)) (d : V → ℕ) : V → ℕ := es.foldl relax d

def run (es : List (Edge V)) (a : V → ℕ) : ℕ → V → ℕ
  | 0 => a
  | n + 1 => sweep es (run es a n)

theorem relax_le (e : Edge V) (d : V → ℕ) (v : V) : relax d e v ≤ d v := by
  by_cases hv : v = e.dst
  · subst v; simp [relax]
  · simp [relax, Function.update_of_ne hv]

theorem sweep_le (es : List (Edge V)) (d : V → ℕ) (v : V) : sweep es d v ≤ d v := by
  induction es generalizing d with
  | nil => exact le_rfl
  | cons e es ih => exact (ih _).trans (relax_le e d v)

theorem run_le (es : List (Edge V)) (a : V → ℕ) (n : ℕ) (v : V) : run es a n v ≤ a v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (sweep_le es _ v).trans ih

theorem sweep_edge (d : V → ℕ) (e : Edge V) (he : e ∈ es) :
    sweep es d e.dst ≤ d e.src + e.len := by
  induction es generalizing d with
  | nil => simp at he
  | cons f fs ih =>
    rcases List.mem_cons.mp he with h | h
    · subst f
      refine (sweep_le fs (relax d e) e.dst).trans ?_
      rw [relax, Function.update_self]
      exact min_le_right _ _
    · exact (ih (relax d f) h).trans (Nat.add_le_add_right (relax_le f d _) _)

theorem Sound.relax (h : Sound a es d) {e : Edge V} (hm : e ∈ es) :
    Sound a es (Dist.relax d e) := by
  intro v
  by_cases he : v = e.dst
  · subst v
    rw [Dist.relax, Function.update_self]
    rcases le_total (d e.dst) (d e.src + e.len) with hl | hr
    · rw [min_eq_left hl]; exact h _
    · rw [min_eq_right hr]; exact .step e hm rfl (h _)
  · rw [Dist.relax, Function.update_of_ne he]
    exact h _

theorem Sound.sweep (h : Sound a es d) (hf : ∀ e ∈ fs, e ∈ es) :
    Sound a es (Dist.sweep fs d) := by
  induction fs generalizing d with
  | nil => exact h
  | cons f fs ih =>
    exact ih (h.relax (hf f (by simp))) (fun e he => hf e (by simp [he]))

theorem run_sound (es : List (Edge V)) (a : V → ℕ) (n : ℕ) :
    Sound a es (run es a n) := by
  induction n with
  | zero => exact fun v => .init v
  | succ n ih => exact ih.sweep (fun _ h => h)

section Finite

variable [Fintype V]

theorem enough (a : V → ℕ) (es : List (Edge V)) (n : ℕ) (hn : Fintype.card V ≤ n) :
    Minimum a es (run es a n) := by
  classical
  let good := fun k => Finset.univ.filter (Settled a es (run es a k))
  have steps (k : ℕ) : (∀ v, Settled a es (run es a k) v) ∨ k ≤ (good k).card := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      have mono (v : V) (h : Settled a es (run es a k) v) :
          Settled a es (run es a (k+1)) v :=
        fun i hi => (sweep_le _ _ _).trans (h i hi)
      by_cases hs : ∀ v, Settled a es (run es a k) v
      · exact Or.inl (fun v => mono v (hs v))
      · obtain ⟨u,h₁,h₂⟩ := some_progress hs (run_le es a k) (sweep_edge (run es a k))
        have hsub : good k ⊂ good (k+1) := by
          constructor
          · intro v hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mono v (Finset.mem_filter.mp hv).2⟩
          · intro hback
            have hu : u ∈ good (k+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩
            exact h₁ (Finset.mem_filter.mp (hback hu)).2
        exact Or.inr (Nat.lt_of_le_of_lt (ih.resolve_left hs) (Finset.card_lt_card hsub))
  refine ⟨run_sound es a n, ?_⟩
  rcases steps n with hs|hs
  · exact hs
  · have hu : good n = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm
      (Finset.card_le_univ _) (hn.trans hs))
    intro v
    exact (Finset.mem_filter.mp (show v ∈ good n by rw [hu]; exact Finset.mem_univ _)).2

end Finite

section Consequences

omit [DecidableEq V]

theorem Minimum.le_init (h : Minimum a es d) (v : V) : d v ≤ a v := h.2 v _ (.init v)

theorem Minimum.bellman (h : Minimum a es d) (e : Edge V) (he : e ∈ es) :
    d e.dst ≤ d e.src + e.len := h.2 _ _ (.step e he rfl (h.1 _))

/-- In particular this covers an endpoint whose only incoming edge is
a mate link, even if that endpoint is unreachable from the real roots. -/
theorem Minimum.unique_in (h : Minimum a es d) (e : Edge V) (he : e ∈ es)
    (hu : ∀ f ∈ es, f.dst = e.dst → f = e) :
    d e.dst = min (a e.dst) (d e.src + e.len) := by
  refine le_antisymm (le_min (h.le_init _) (h.bellman e he)) ?_
  have hp := h.1 e.dst
  generalize d e.dst = k at hp ⊢
  generalize hx : e.dst = v at hp
  cases hp with
  | init =>
    rw [← hx]
    exact min_le_left _ _
  | @step w j f hm hs hp =>
    have hf := hu f hm hx.symm
    subst f
    rw [← hs] at hp
    exact (min_le_right _ _).trans (Nat.add_le_add_right (h.2 _ _ hp) _)

/-- Geodesic trace from an actual root, with every edge witnessing
equality in its Bellman bound. -/
inductive Route (a : V → ℕ) (es : List (Edge V)) (d : V → ℕ) (D : ℕ) : V → Prop
  | root (v : V) (ha : a v = 0) (hd : d v = 0) : Route a es d D v
  | step (e : Edge V) (he : e ∈ es) (h : Route a es d D e.src)
      (ht : d e.dst = d e.src + e.len) (hb : d e.dst ≤ D) : Route a es d D e.dst

theorem Minimum.route (h : Minimum a es d) {D : ℕ} (ha : ∀ v, a v = 0 ∨ D < a v)
    {v : V} (hv : d v ≤ D) : Route a es d D v := by
  have help (u : V) (k : ℕ) (hp : Path a es u k) (he : d u = k)
      (hb : k ≤ D) : Route a es d D u := by
    induction hp with
    | init v =>
      have hr := (ha v).resolve_right (not_lt_of_ge hb)
      exact .root v hr (he.trans hr)
    | @step v t e hm hs hp ih =>
      subst v
      have h₁ := h.bellman e hm
      have h₂ := h.2 _ _ hp
      exact .step e hm (ih (by omega) (by omega)) (by omega) (by omega)
  exact help v _ (h.1 v) rfl hv

end Consequences
end WMI.GX.Dist


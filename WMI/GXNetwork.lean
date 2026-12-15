import WMI.GXDistance
import Mathlib.Data.Fintype.Sum

/-!
# The static graph for Hungarian search

This file enumerates the graph from the live dictionaries, not from
abstract shortest-path labels. The reference sweep here uses functions
on a finite vertex set; it is not a charge for the packed implementation.
-/
namespace WMI.GX.Net

open WMI.GX.Dist

variable {E K : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K}

abbrev V (E : Type) (r : ℕ) := Bool × (E ⊕ Fin r)
abbrev Labels (E : Type) (r : ℕ) := E ⊕ Fin r → ℤ

def matched {c : Scale D₀ D₁} (s : c.At) (e : E) : Prop :=
  ∃ i, s.b₀ i = .inl e

instance [DecidableEq E] {c : Scale D₀ D₁} (s : c.At) (e : E) :
    Decidable (matched s e) := by unfold matched; infer_instance

def initial [DecidableEq E] {c : Scale D₀ D₁} (s : c.At) : V E r → ℕ
  | (false, .inr k) => if ∃ i, s.b₀ i = .inr k then 0 else 5 * r + 1
  | _ => 5 * r + 1

def back (e : E) : Edge (V E r) := ⟨(true,.inl e), (false,.inl e), 0⟩

def forward (c : Scale D₀ D₁) (x y : Labels E r) (e : E) : Edge (V E r) :=
  ⟨(false,.inl e), (true,.inl e), (x (.inl e) + y (.inl e) - c.w e + 1).toNat⟩

def left {c : Scale D₀ D₁} (s : c.At) (x : Labels E r) (i : Fin r) (e : E) :
    Edge (V E r) :=
  ⟨(false,s.b₀ i), (false,.inl e), (x (s.b₀ i) - x (.inl e)).toNat⟩

def right {c : Scale D₀ D₁} (s : c.At) (y : Labels E r) (i : Fin r) (e : E) :
    Edge (V E r) :=
  ⟨(true,.inl e), (true,s.b₁ i), (y (s.b₁ i) - y (.inl e)).toNat⟩

variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r} {Δ : ℕ}

inductive Arc (s : c.At) (x y : Labels E r) : Edge (V E r) → Prop
  | back (e : E) (hm : matched s e) : Arc s x y (Net.back e)
  | forward (e : E) (hm : ¬ matched s e) : Arc s x y (Net.forward c x y e)
  | left (e : E) (i : Fin r) (hm : ¬ matched s e) (hn : s.A₀ i (.inl e) ≠ 0) :
      Arc s x y (Net.left s x i e)
  | right (e : E) (i : Fin r) (hm : ¬ matched s e) (hn : s.A₁ i (.inl e) ≠ 0) :
      Arc s x y (Net.right s y i e)

variable [DecidableEq E] [DecidableEq K]

def edges (s : c.At) (x y : Labels E r) (labels : List E) : List (Edge (V E r)) :=
  labels.flatMap fun e =>
    if matched s e then [back e]
    else forward c x y e :: (List.finRange r).flatMap fun i =>
      (if s.A₀ i (.inl e) = 0 then [] else [left s x i e]) ++
      (if s.A₁ i (.inl e) = 0 then [] else [right s y i e])

variable {labels : List E}

theorem mem_edges (hl : ∀ e, e ∈ labels) (a : Edge (V E r)) :
    a ∈ edges s x y labels ↔ Arc s x y a := by
  unfold edges
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, _, ha⟩
    split at ha
    next hm =>
      rw [List.mem_singleton] at ha
      subst a
      exact .back e hm
    next hm =>
      rcases List.mem_cons.mp ha with h|h
      · subst a; exact .forward e hm
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp hi with h₀|h₁
        · split at h₀
          · simp at h₀
          next hn =>
            rw [List.mem_singleton] at h₀
            subst a
            exact .left e i hm hn
        · split at h₁
          · simp at h₁
          next hn =>
            rw [List.mem_singleton] at h₁
            subst a
            exact .right e i hm hn
  · intro h
    cases h with
    | back e hm => exact ⟨e, hl e, by simp [hm]⟩
    | forward e hm => exact ⟨e, hl e, by simp [hm]⟩
    | left e i hm hn =>
      refine ⟨e, hl e, ?_⟩
      rw [ite_eq_right hm]
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨i,by simp, List.mem_append.mpr (.inl (by simp [hn]))⟩))
    | right e i hm hn =>
      refine ⟨e, hl e, ?_⟩
      rw [ite_eq_right hm]
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨i,by simp, List.mem_append.mpr (.inr (by simp [hn]))⟩))

variable {d : V E r → ℕ}

theorem agree (hl : ∀ e, e ∈ labels) (h : Minimum (initial s) (edges s x y labels) d)
    {e : E} (hm : matched s e) : d (false,.inl e) = d (true,.inl e) := by
  have hx : ∀ f ∈ edges s x y labels, f.dst = (back e).dst → f = back e := by
    intro f hf
    rw [mem_edges hl] at hf
    cases hf with
    | back a _ =>
      intro he
      simp only [back, Prod.mk.injEq, Sum.inl.injEq, true_and] at he
      subst a; rfl
    | left a i hn _ =>
      intro he
      simp only [left, back, Prod.mk.injEq, Sum.inl.injEq, true_and] at he
      subst a
      exact False.elim (hn hm)
    | forward => simp [forward,back]
    | right => simp [right,back]
  have hu := h.unique_in _ ((mem_edges hl _).mpr (.back e hm)) hx
  have ht := h.le_init (true,.inl e)
  simp [initial] at ht
  simpa [back, initial, min_eq_right ht] using hu

/-- The saturated shortest-distance vector satisfies every local
inequality used by the price adjustment. -/
theorem graph_bellman (p : Prices c s x y Δ) (hl : ∀ e, e ∈ labels)
    (h : Minimum (initial s) (edges s x y labels) d) :
    Bellman c s x y (fun u => d (false,u)) (fun u => d (true,u)) := by
  constructor
  · intro i e hn
    by_cases hm : matched s e
    · obtain ⟨j,hj⟩ := hm
      rw [← hj] at hn ⊢
      have hij : i = j := by
        by_contra hne
        exact hn ((s.left.basic_entry i j).trans (ite_eq_right hne))
      subst j; omega
    · have hx := h.bellman _ ((mem_edges hl _).mpr (.left e i hm hn))
      simp only [left] at hx
      have := p.left i e hn
      omega
  · intro i e hn
    by_cases hm : matched s e
    · obtain ⟨j,hj⟩ := hm
      have hr : s.b₁ (s.ρ j) = .inl e := by
        have hA := s.aligned j
        rw [hj] at hA
        generalize s.b₁ (s.ρ j) = f at hA ⊢
        cases hA
        rfl
      rw [← hr] at hn ⊢
      have hij : i = s.ρ j := by
        by_contra hne
        exact hn ((s.right.basic_entry i (s.ρ j)).trans (ite_eq_right hne))
      rw [hij]; omega
    · have hx := h.bellman _ ((mem_edges hl _).mpr (.right e i hm hn))
      simp only [right] at hx
      have := p.right i e hn
      omega
  · intro e
    have := p.lower e
    by_cases hm : matched s e
    · have := agree hl h hm
      omega
    · have ht := h.bellman _ ((mem_edges hl _).mpr (.forward e hm))
      simp only [forward] at ht
      omega
  · exact fun i e he => agree hl h ⟨i,he⟩
  · intro i j hj
    have ht := h.le_init (false,.inr j)
    simpa [initial, show ∃ k, s.b₀ k = .inr j from ⟨i,hj⟩] using ht

omit [DecidableEq K] in
theorem initial_cases (s : c.At) (v : V E r) :
    initial s v = 0 ∨ initial s v = 5*r+1 := by
  rcases v with ⟨side,e|j⟩ <;> cases side <;> simp [initial]
  exact or_iff_not_imp_left.mpr (fun h i hi => h ⟨i,hi⟩)

/-- If the current step has exhausted every left singleton, there is
no zero-length route to any right singleton. -/
theorem positive (hl : ∀ e, e ∈ labels)
    (h : Minimum (initial s) (edges s x y labels) d)
    (hex : ∀ i j e, s.b₀ i = .inr j → s.A₀ i (.inl e) ≠ 0 → x (.inl e) < x (.inr j))
    (k : Fin r) : 0 < d (true,.inr k) := by
  have help (v : V E r) (hp : Route (initial s) (edges s x y labels) d 0 v) :
      ∃ j, v = (false,.inr j) := by
    induction hp with
    | root v ha _ =>
      rcases v with ⟨side,e|j⟩ <;> cases side <;> simp [initial] at ha ⊢
    | step a he _ ht hb ih =>
      obtain ⟨j,hj⟩ := ih
      rw [mem_edges hl] at he
      cases he with
      | left e i _ hn =>
        simp only [left, Prod.mk.injEq, true_and] at hj
        have hx := hex i j e hj hn
        simp only [left, hj] at ht hb
        omega
      | back => simp [back] at hj
      | forward => simp [forward] at hj
      | right => simp [right] at hj
  by_contra hn
  have ha (v : V E r) : initial s v = 0 ∨ 0 < initial s v := by omega
  obtain ⟨j,he⟩ := help _ (h.route ha (not_lt.mp hn))
  cases he

/-- A path made solely of tight exchanges and eligible mate edges in
the adjusted state, starting at an actually surviving root. -/
inductive TightPath (s : c.At) (x y : Labels E r) : V E r → Prop
  | root (i j : Fin r) (he : s.b₀ i = .inr j) : TightPath s x y (false,.inr j)
  | step {u v : V E r} (hp : TightPath s x y u) (he : Arc s x y ⟨u,v,0⟩) :
      TightPath s x y v

theorem route_tight (p : Prices c s x y Δ) (hl : ∀ e, e ∈ labels)
    {D : ℕ} {v : V E r} (hp : Route (initial s) (edges s x y labels) d D v) :
    TightPath s (lowerPrice x (fun u => d (false,u)) D)
      (raisePrice y (fun u => d (true,u)) D) v := by
  induction hp with
  | root v ha _ =>
    rcases v with ⟨side,e|j⟩ <;> cases side <;> simp [initial] at ha
    obtain ⟨i,hi⟩ := ha
    exact .root i j hi
  | step a he _ ht hb ih =>
    refine .step ih ?_
    rw [mem_edges hl] at he
    cases he with
    | back e _ => exact .back e (by assumption)
    | forward e hm =>
      let X := lowerPrice x (fun u => d (false,u)) D
      let Y := raisePrice y (fun u => d (true,u)) D
      have h := Arc.forward (c := c) (x := X) (y := Y) e hm
      have hz : (X (.inl e) + Y (.inl e) - c.w e + 1).toNat = 0 := by
        have := p.lower e
        simp only [forward] at ht hb
        simp only [X, Y, lowerPrice, raisePrice]
        omega
      unfold forward at h
      rw [hz] at h
      exact h
    | left e i hm hn =>
      let X := lowerPrice x (fun u => d (false,u)) D
      let Y := raisePrice y (fun u => d (true,u)) D
      have h := Arc.left (c := c) (x := X) (y := Y) e i hm hn
      have hz : (X (s.b₀ i) - X (.inl e)).toNat = 0 := by
        have := p.left i e hn
        simp only [left] at ht hb
        simp only [X, lowerPrice]
        omega
      unfold left at h
      rw [hz] at h
      exact h
    | right e i hm hn =>
      let X := lowerPrice x (fun u => d (false,u)) D
      let Y := raisePrice y (fun u => d (true,u)) D
      have h := Arc.right (c := c) (x := X) (y := Y) e i hm hn
      have hz : (Y (s.b₁ i) - Y (.inl e)).toNat = 0 := by
        have := p.right i e hn
        simp only [right] at ht hb
        simp only [Y, raisePrice]
        omega
      unfold right at h
      rw [hz] at h
      exact h

variable [Fintype E]

/-- The actual finite-sweep specification, with no distance or reachability
input. Only the current price invariant, positive deficit and the ordinary
post-exhaustion condition are needed. -/
theorem search (p : Prices c s x y Δ) (hl : ∀ e, e ∈ labels)
    (hd : 0 < s.deficit)
    (hex : ∀ i j e, s.b₀ i = .inr j → s.A₀ i (.inl e) ≠ 0 → x (.inl e) < x (.inr j)) :
    let es := edges s x y labels
    let dist := run es (initial s) (Fintype.card (V E r))
    ∃ D : ℕ, 0 < D ∧ D < 5*r+1 ∧
      (∃ i k, s.b₁ i = .inr k ∧ dist (true,.inr k) = D ∧
        Route (initial s) es dist D (true,.inr k) ∧
        TightPath s (lowerPrice x (fun u => dist (false,u)) D)
          (raisePrice y (fun u => dist (true,u)) D) (true,.inr k)) ∧
      (∀ i k, s.b₁ i = .inr k → D ≤ dist (true,.inr k)) ∧
      Prices c s (lowerPrice x (fun u => dist (false,u)) D)
        (raisePrice y (fun u => dist (true,u)) D) (Δ + D) := by
  classical
  let es := edges s x y labels
  let dist := run es (initial s) (Fintype.card (V E r))
  have hm : Minimum (initial s) es dist := enough _ _ _ le_rfl
  have hb := graph_bellman p hl hm
  obtain ⟨i,k,hi,hk⟩ := p.below_sentinel hb hd
  have hw : ∃ D : ℕ, ∃ i k, s.b₁ i = .inr k ∧ dist (true,.inr k) = D :=
    ⟨_,i,k,hi,rfl⟩
  let D := Nat.find hw
  have hmin (i j : Fin r) (he : s.b₁ i = .inr j) : D ≤ dist (true,.inr j) :=
    Nat.find_min' hw ⟨i,j,he,rfl⟩
  have hup : D < 5*r+1 := (hmin _ _ hi).trans_lt hk
  obtain ⟨i',k',hi',hk'⟩ := Nat.find_spec hw
  have hp : 0 < D := (positive hl hm hex k').trans_eq hk'
  have ha (v : V E r) : initial s v = 0 ∨ D < initial s v := by
    rcases initial_cases s v with h|h
    · exact .inl h
    · exact .inr (h.symm ▸ hup)
  have ht := hm.route ha (le_of_eq hk')
  exact ⟨D, hp, hup, ⟨i',k',hi',hk',ht,route_tight p hl ht⟩, hmin, p.adjust hb D hmin⟩

end WMI.GX.Net


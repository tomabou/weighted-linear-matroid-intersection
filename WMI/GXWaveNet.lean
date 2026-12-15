import WMI.GXDialNet
import WMI.GXWaveCost

/-!
# Static restart as a sequence of bulk waves

Free left vertices have rank 0, free right rank 1, right basic
rank 2, and left basic rank 3. Every back edge in this ordering
comes out of one of the r left basic slots. This is a scheduler
bound, not a claim that scalar edge enumeration is free. Its
implementation still needs packed row and column arithmetic.
-/

namespace WMI.GX.Net
open WMI.GX.Dist

variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r} {labels : List E}

theorem vertices_distinct (nd : labels.Nodup) (r : ℕ) :
    (vertices labels r).Nodup := by
  let all : List (E ⊕ Fin r) := labels.map Sum.inl ++ (List.finRange r).map Sum.inr
  have ha : all.Nodup := by
    refine List.nodup_append.mpr
      ⟨nd.map Sum.inl_injective,(List.nodup_finRange _).map Sum.inr_injective,?_⟩
    intro v hv u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
    simp
  refine List.nodup_append.mpr ⟨ha.map (by simp [Function.Injective]),
    ha.map (by simp [Function.Injective]),?_⟩
  intro v hv u hu
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
  simp

variable [DecidableEq E]

def anchors (s : c.At) : Finset (V E r) := Finset.univ.image fun i => (false,s.b₀ i)

theorem anchors_size (s : c.At) : (anchors s).card ≤ r :=
  Finset.card_image_le.trans (by simp)

theorem is_anchor (s : c.At) (i : Fin r) : (false,s.b₀ i) ∈ anchors s :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

def kind (s : c.At) : V E r → ℕ
  | (false,z) => if (false,z) ∈ anchors s then 3 else 0
  | (true,.inl e) => if matched s e then 2 else 1
  | (true,.inr _) => 2

theorem kind_bound (s : c.At) (v : V E r) : kind s v < 4 := by
  rcases v with ⟨i,e|k⟩ <;> cases i <;> simp [kind] <;> split <;> decide

theorem kind_right (s : c.At) (i : Fin r) : kind s (true,s.b₁ i) = 2 := by
  cases hb : s.b₁ i with
  | inr => rfl
  | inl e => simp [kind,matched_right hb]

theorem kind_step {e : Edge (V E r)} (ha : Arc s x y e) (hne : e.src ∉ anchors s) :
    kind s e.src < kind s e.dst := by
  cases ha with
  | back e hm =>
    obtain ⟨i,hi⟩ := hm
    have hz : (false,Sum.inl e) ∈ anchors s := hi ▸ is_anchor s i
    simp [back,kind,hz,show matched s e from ⟨i,hi⟩]
  | forward e hm => simp [forward,kind,hm] at hne ⊢; simp [hne]
  | left e i _ _ => exact False.elim (hne (is_anchor s i))
  | right e i hm _ =>
    change kind s (true,.inl e) < kind s (true,s.b₁ i)
    rw [kind_right]
    simp [kind,hm]

variable [DecidableEq K]

/-- The only operation on a large vertex domain at an anchor
is one left basic row. Targets in that row are subject to the
current matching and nonzero mask. -/
def row (s : c.At) (x : Labels E r) (labels : List E) (v : V E r) : List (Edge (V E r)) :=
  if v ∈ anchors s then
    (List.finRange r).flatMap fun i =>
      if (false,s.b₀ i) = v then
        labels.flatMap fun e =>
          if ¬ matched s e ∧ s.A₀ i (.inl e) ≠ 0 then [left s x i e] else []
      else []
  else []

def rest (s : c.At) (x y : Labels E r) : V E r → List (Edge (V E r))
  | (_, .inr _) => []
  | (false,.inl e) => if matched s e then [] else [forward c x y e]
  | (true,.inl e) => if matched s e then [back e] else
      (List.finRange r).flatMap fun i =>
        if s.A₁ i (.inl e) ≠ 0 then [right s y i e] else []

def rows (s : c.At) (x y : Labels E r) (labels : List E) (v : V E r) :=
  row s x labels v ++ rest s x y v

theorem rows_source (hl : ∀ e, e ∈ labels) (v : V E r) :
    Dial.Row (edges s x y labels) v (rows s x y labels v) := by
  intro z
  rw [rows,List.mem_append,mem_edges hl]
  constructor
  · rintro (h|h)
    · unfold row at h
      split at h
      next =>
        obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
        split at h
        next hv =>
          obtain ⟨e,_,h⟩ := List.mem_flatMap.mp h
          split at h
          next he =>
            obtain rfl := List.mem_singleton.mp h
            exact ⟨.left e i he.1 he.2,hv⟩
          · simp at h
        · simp at h
      · simp at h
    · rcases v with ⟨i,e|k⟩
      · cases i
        · rw [rest] at h
          split at h
          · simp at h
          next hm =>
            obtain rfl := List.mem_singleton.mp h
            exact ⟨.forward e hm,rfl⟩
        · rw [rest] at h
          split at h
          next hm =>
            obtain rfl := List.mem_singleton.mp h
            exact ⟨.back e hm,rfl⟩
          next hm =>
            obtain ⟨i,_,h⟩ := List.mem_flatMap.mp h
            split at h
            next hn =>
              obtain rfl := List.mem_singleton.mp h
              exact ⟨.right e i hm hn,rfl⟩
            · simp at h
      · simp [rest] at h
  · rintro ⟨ha,rfl⟩
    cases ha with
    | back e hm => exact .inr (by simp [back,rest,hm])
    | forward e hm => exact .inr (by simp [forward,rest,hm])
    | left e i hm hn =>
      left
      change _ ∈ row s x labels (false,s.b₀ i)
      rw [row,ite_eq_left (is_anchor s i)]
      refine List.mem_flatMap.mpr ⟨i,by simp,?_⟩
      rw [ite_eq_left rfl]
      exact List.mem_flatMap.mpr ⟨e,hl e,by simp [hm,hn]⟩
    | right e i hm hn =>
      right
      change _ ∈ rest s x y (true,.inl e)
      rw [rest,ite_eq_right hm]
      exact List.mem_flatMap.mpr ⟨i,by simp,by simp [hn]⟩

def waves (s : c.At) (x y : Labels E r) (labels : List E) :=
  Wave.search (5*r+1) (initial s) (vertices labels r) (rows s x y labels) r

theorem waves_exact [Fintype E] (s : c.At) (x y : Labels E r)
    (hl : ∀ e, e ∈ labels) (nd : labels.Nodup) :
    let result := waves s x y labels
    result.2.label = run (edges s x y labels) (initial s) (Fintype.card (V E r)) ∧
    result.1.length ≤ 29*r+5 ∧ result.1.flatten.Nodup := by
  have ha (v : V E r) : initial s v ≤ 5*r+1 := by
    rcases initial_cases s v with h|h <;> omega
  have h := Wave.exact ha (vertices_cover hl) (vertices_distinct nd r)
    (rows_source (s:=s) (x:=x) (y:=y) hl) (kind_bound s)
    (fun e he => kind_step ((mem_edges hl _).mp he)) (anchors_size s)
  exact ⟨h.1,h.2.1.trans (by omega),h.2.2⟩

end WMI.GX.Net

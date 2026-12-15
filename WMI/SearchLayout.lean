import WMI.SearchRows
import WMI.GXTags
import WMI.GXEpoch

/-!
# Exact frozen rows on permanent layout slots

Decode target labels to either free slots (left) or basis slots (right).
The inverse scan below is a semantic specification, not a time bound for
maintaining the inverse permutation. For live sources the slot scan
and the DFS support row agree, including order and the consumed bit.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {F E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}
variable {z : Layout (E ⊕ Fin r) F K r}

def decode (tag : F → ℕ) (slots : List F) (row : List ℕ) : List F :=
  row.filterMap (fun t => slots.find? (fun j => decide (tag j = t)))

theorem decode_map {tag : F → ℕ} {slots : List F} {row : List ℕ}
    (cover : ∀ j, j ∈ slots) (full : ∀ t ∈ row, ∃ j, tag j = t) :
    (decode tag slots row).map tag = row := by
  induction row with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨j,hj⟩ := full t (by simp)
    have hx : (slots.find? (fun i => decide (tag i = t))).isSome :=
      List.find?_isSome.mpr ⟨j,cover j,by simp [hj]⟩
    cases he : slots.find? (fun i => decide (tag i = t)) with
    | none => simp [he] at hx
    | some i =>
      have hi : tag i = t := by simpa using List.find?_some he
      have hh := ih (fun u hu => full u (List.mem_cons_of_mem _ hu))
      simp only [decode,List.filterMap_cons,he,List.map_cons,hi] at hh ⊢
      rw [hh]

theorem decoded_mem {tag : F → ℕ} {slots : List F} {row : List ℕ} (inj : Function.Injective tag)
    (cover : ∀ j, j ∈ slots) (j : F) :
    j ∈ decode tag slots row ↔ tag j ∈ row := by
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp h
    have hj : tag j = t := by simpa using List.find?_some he
    rwa [hj]
  · intro h
    refine List.mem_filterMap.mpr ⟨tag j,h,?_⟩
    cases he : slots.find? (fun i => decide (tag i = tag j)) with
    | none => exact False.elim (List.find?_eq_none.mp he j (cover j) (by simp))
    | some i =>
      have hi : tag i = tag j := by simpa using List.find?_some he
      rw [inj hi]

theorem decoded_order {tag : F → ℕ} {slots : List F} {row : List ℕ}
    {key : F → ℕ} {level : ℕ → ℕ}
    (hk : ∀ j, key j = level (tag j))
    (order : row.Pairwise (fun a b => level b < level a ∨ (level a = level b ∧ a ≤ b))) :
    (decode tag slots row).Pairwise (fun a b => key b ≤ key a) := by
  refine List.Pairwise.filterMap _ ?_ order
  intro a b hab i hi j hj
  have h₁ : tag i = a := by simpa using List.find?_some hi
  have h₂ : tag j = b := by simpa using List.find?_some hj
  rw [hk,hk,h₁,h₂]
  omega

omit [Field K] in
theorem free_inj (p : Priority E r) (z : Layout (E ⊕ Fin r) F K r) :
    Function.Injective (fun j => p.tag (z.free j)) := by
  intro i j e
  exact Sum.inr.inj (z.labels.injective (p.inj e))

omit [Field K] in
theorem basic_inj (p : Priority E r) (z : Layout (E ⊕ Fin r) F K r) :
    Function.Injective (fun i => p.tag (z.basic i)) := by
  intro i j e
  exact Sum.inl.inj (z.labels.injective (p.inj e))

theorem left_free (hz : z.basic = s.b₀) {j : F} {e : E} (he : z.free j = .inl e) :
    ¬matched s e := by
  rintro ⟨i,hi⟩
  rw [← hz] at hi
  exact z.disjoint i j (hi.trans he.symm)

theorem right_free (hz : z.basic = s.b₁) {j : F} {e : E} (he : z.free j = .inl e) :
    ¬matched s e := by
  rintro ⟨i,hi⟩
  have h := s.aligned i
  rw [hi] at h
  have hh : s.b₁ (s.ρ i) = .inl e := by
    generalize s.b₁ (s.ρ i) = u at h ⊢
    cases h
    rfl
  rw [← hz] at hh
  exact z.disjoint _ _ (hh.trans he.symm)

variable [DecidableEq E] [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)

def leftSlots (z : Layout (E ⊕ Fin r) F K r) (slots : List F) (i : Fin r) :=
  let f := freeze hp ht hl mask cut
  decode (fun j => p.tag (z.free j)) slots (f.row f.cols false (p.tag (z.basic i)))

def rightSlots (z : Layout (E ⊕ Fin r) F K r) (j : F) :=
  let f := freeze hp ht hl mask cut
  decode (fun i => p.tag (z.basic i)) (List.finRange r)
    (f.row f.cols true (p.tag (z.free j)))

theorem left_exact (hz : z.basic = s.b₀) {slots : List F} (cover : ∀ j, j ∈ slots) (i : Fin r) :
    let f := freeze hp ht hl mask cut
    (leftSlots hp ht hl mask cut z slots i).map (fun j => p.tag (z.free j)) =
      f.row f.cols false (p.tag (s.b₀ i)) := by
  intro f
  unfold leftSlots
  rw [hz]
  apply decode_map cover
  intro t ht'
  obtain ⟨_,_,e,_,he,hfree,_⟩ := (row_left hp ht hl mask cut _ _).mp ht'
  obtain ⟨u,hu⟩ := z.labels.surjective (.inl e)
  cases u with
  | inl k =>
    exact False.elim (hfree ⟨k,by rw [← hz]; exact hu⟩)
  | inr j => exact ⟨j, (congrArg p.tag hu).trans he⟩

theorem right_exact (hz : z.basic = s.b₁) (j : F) :
    let f := freeze hp ht hl mask cut
    (rightSlots hp ht hl mask cut z j).map (fun i => p.tag (z.basic i)) =
      f.row f.cols true (p.tag (z.free j)) := by
  intro f
  apply decode_map (by simp)
  intro t ht'
  obtain ⟨_,i,_,_,he,_⟩ := (row_right hp ht hl mask cut _ _).mp ht'
  exact ⟨i,by rw [hz]; exact he⟩

variable {slots : List F} {d : Table (Fin r) F K} {q : Table F (Fin r) K}

theorem left_slot_iff (hz : z.basic = s.b₀) (ha : z.A = s.A₀)
    (hd : d.a = z.grid)
    (hb : ∀ i, (d.src i).p = x (z.basic i))
    (hf : ∀ j e, z.free j = .inl e → (d.tgt j).p = x (.inl e))
    (cover : ∀ j, j ∈ slots) (i : Fin r) (j : F) {e : E} (he : z.free j = .inl e) :
    j ∈ leftSlots hp ht hl mask cut z slots i ↔
      mask false (p.tag (z.free j)) = false ∧ d.Tight i j := by
  unfold leftSlots
  rw [decoded_mem (free_inj p z) cover]
  rw [hz,he]
  refine (left_cell hp ht hl mask cut i e).trans ?_
  simp only [Table.Tight,hd,Layout.grid,Matrix.submatrix_apply,id_eq,ha,hb,hz,hf j e he,he,
    left_free hz he,not_false_eq_true,true_and]

theorem right_slot_iff (hz : z.basic = s.b₁) (ha : z.A = s.A₁)
    (hd : q.a = z.grid.transpose)
    (hb : ∀ i, (q.tgt i).p = -y (z.basic i))
    (hf : ∀ j e, z.free j = .inl e → (q.src j).p = -y (.inl e))
    (j : F) (i : Fin r) {e : E} (he : z.free j = .inl e) :
    i ∈ rightSlots hp ht hl mask cut z j ↔
      mask true (p.tag (z.basic i)) = false ∧ q.Tight j i := by
  unfold rightSlots
  rw [decoded_mem (basic_inj p z) (by simp)]
  rw [hz,he]
  refine (right_cell hp ht hl mask cut e i).trans ?_
  simp only [Table.Tight,hd,Layout.grid,Matrix.transpose_apply,Matrix.submatrix_apply,id_eq,ha,
    hb,hz,hf j e he,he,right_free hz he,not_false_eq_true,true_and,neg_inj]
  rw [eq_comm (a:=y (.inl e))]

/-- Right free slots holding retired singletons cannot start a real
exchange. Use a sorted fallback for these rows so the total row API
covers even a hypothetical query at an inactive source. -/
def rightCandidates (z : Layout (E ⊕ Fin r) F K r) (q : Table F (Fin r) K) (j : F) :=
  match z.free j with
  | .inl _ => rightSlots hp ht hl mask cut z j
  | .inr _ => (List.finRange r).mergeSort (fun a b => decide ((q.tgt b).t ≤ (q.tgt a).t))

theorem left_frozen (hz : z.basic = s.b₀) (ha : z.A = s.A₀)
    (hd : d.a = z.grid)
    (hb : ∀ i, (d.src i).p = x (z.basic i))
    (hf : ∀ j e, z.free j = .inl e → (d.tgt j).p = x (.inl e))
    (hkey : ∀ j, (d.tgt j).t = p.t false (p.tag (z.free j)))
    (cover : ∀ j, j ∈ slots) (used : F → Bool)
    (active : ∀ j, used j = false → mask false (p.tag (z.free j)) = false)
    (shadow : ∀ j k, z.free j = .inr k → used j = true) :
    d.Frozen d (leftSlots hp ht hl mask cut z slots) used := by
  refine ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro i j hu hx
    cases he : z.free j with
    | inr k => rw [shadow j k he] at hu; contradiction
    | inl e =>
      exact (left_slot_iff hp ht hl mask cut hz ha hd hb hf cover i j he).mpr ⟨active j hu,hx⟩
  · intro i
    exact decoded_order hkey (row_sorted hp ht hl mask cut false _)

theorem right_frozen (hz : z.basic = s.b₁) (ha : z.A = s.A₁)
    (hd : q.a = z.grid.transpose)
    (hb : ∀ i, (q.tgt i).p = -y (z.basic i))
    (hf : ∀ j e, z.free j = .inl e → (q.src j).p = -y (.inl e))
    (hkey : ∀ i, (q.tgt i).t = p.t true (p.tag (z.basic i)))
    (used : Fin r → Bool)
    (active : ∀ i, used i = false → mask true (p.tag (z.basic i)) = false) :
    q.Frozen q (rightCandidates hp ht hl mask cut z q) used := by
  refine ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro j i hu hx
    unfold rightCandidates
    cases he : z.free j with
    | inr k => simp
    | inl e =>
      exact (right_slot_iff hp ht hl mask cut hz ha hd hb hf j i he).mpr ⟨active i hu,hx⟩
  · intro j
    unfold rightCandidates
    cases he : z.free j with
    | inl e =>
      exact decoded_order hkey (row_sorted hp ht hl mask cut true _)
    | inr k =>
      simp only
      have hs := List.pairwise_mergeSort
        (le := fun a b => decide ((q.tgt b).t ≤ (q.tgt a).t))
        (by intro a b c h₁ h₂; simp at *; omega)
        (by intro a b; simp; omega) (List.finRange r)
      simpa using hs

end WMI.GX.Net.Priority

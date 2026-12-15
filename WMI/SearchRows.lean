import WMI.SearchNetwork

/-!
# Frozen rows in original priority order

The upper children followed by the return packet are exactly the full
row, not merely a permutation. Rules for membership on both sides reduce
these ordered lists to actual nonzero tight dictionary entries with a
common unspent test.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}

theorem columns_sorted (p : Priority E r) (s : c.At) (labels : List E) :
    (p.columns s labels).Pairwise (fun a b => p.ordered a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b d h₁ h₂
    simp only [ordered,decide_eq_true_eq] at h₁ h₂ ⊢
    omega
  · intro a b
    simp only [ordered,Bool.or_eq_true,decide_eq_true_eq]
    omega

theorem columns_by_rank (p : Priority E r) (s : c.At) (labels : List E) :
    (p.columns s labels).Pairwise (fun a b => p.rank b ≤ p.rank a) := by
  refine (p.columns_sorted s labels).imp ?_
  intro a b he
  simp only [ordered,decide_eq_true_eq] at he
  omega

theorem append_split {l : Seen} {rank : Node → ℕ}
    (h : l.Pairwise (fun a b => rank b ≤ rank a)) (cut : ℕ) :
    l.filter (fun v => decide (cut ≤ rank v)) ++ l.filter (fun v => decide (rank v < cut)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp h
    by_cases hi : cut ≤ rank a
    · simp [hi,Nat.not_lt.mpr hi,ih ht]
    · have empty : l.filter (fun v => decide (cut ≤ rank v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv
        simp only [decide_eq_true_eq]
        have := ha v hv
        omega
      have hh := ih ht
      rw [empty,List.nil_append] at hh
      simp [hi,Nat.lt_of_not_ge hi,empty,hh]

theorem row_table (f : Frozen) (i : Bool) (g : ℕ) (cols : Seen) :
    (f.row cols i g).map (Node.target i) = table cols f.dag.support (.source i g) := by
  induction cols with
  | nil => rfl
  | cons v cols ih =>
    cases v with
    | source => exact ih
    | target k a =>
      by_cases he : i = k ∧ f.edge i g a = true
      · obtain ⟨rfl,h⟩ := he
        simp [Frozen.row,table,Graph.support,Frozen.dag,Frozen.graph,h] at ih ⊢
        exact ih
      · simp [Frozen.row,table,Graph.support,Frozen.dag,Frozen.graph,he] at ih ⊢
        exact ih

variable [DecidableEq E] [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem split_order (i : Bool) (g : ℕ) :
    let f := freeze hp ht hl mask cut
    f.dag.highChildren (.source i g) ++ table f.dag.columns f.dag.support (.source i g) =
      f.dag.lowChildren (.source i g) := by
  let f := freeze hp ht hl mask cut
  change (f.row (f.cols.filter (fun v => decide (cut ≤ p.rank v))) i g).map (Node.target i) ++
    table (f.cols.filter (fun v => decide (p.rank v < cut))) f.dag.support (.source i g) =
      (f.row f.cols i g).map (Node.target i)
  rw [row_table,row_table]
  unfold table
  rw [← List.filter_append]
  exact congrArg (List.filter _) (append_split (p.columns_by_rank s labels) cut)

theorem row_sorted (i : Bool) (g : ℕ) :
    let f := freeze hp ht hl mask cut
    (f.row f.cols i g).Pairwise (fun a b => p.t i b < p.t i a ∨
      (p.t i a = p.t i b ∧ a ≤ b)) := by
  let f := freeze hp ht hl mask cut
  have h : ((f.row f.cols i g).map (Node.target i)).Pairwise (fun a b => p.ordered a b = true) := by
    rw [row_table]
    exact (p.columns_sorted s labels).filter _
  rw [List.pairwise_map] at h
  refine h.imp ?_
  intro a b e
  simp [ordered,rank] at e
  exact e

theorem row_nodup (i : Bool) (g : ℕ) :
    let f := freeze hp ht hl mask cut
    (f.row f.cols i g).Nodup := by
  let f := freeze hp ht hl mask cut
  have h : ((f.row f.cols i g).map (Node.target i)).Nodup := by
    rw [row_table]
    exact f.distinct.filter _
  exact h.of_map _

theorem row_left (g t : ℕ) :
    let f := freeze hp ht hl mask cut
    t ∈ f.row f.cols false g ↔ mask false t = false ∧
      ∃ (i : Fin r) (e : E), p.tag (s.b₀ i) = g ∧ p.tag (.inl e) = t ∧
      ¬matched s e ∧ s.A₀ i (.inl e) ≠ 0 ∧ x (s.b₀ i) = x (.inl e) := by
  intro f
  rw [show t ∈ f.row f.cols false g ↔ _ from f.mem_row _ _ _ _]
  simp only [Frozen.edge,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨_,he,hm⟩
    obtain ⟨a,ha,hz,hs,hd⟩ := (adj_iff hp ht hl mask cut).mp he
    cases ha with
    | back e hh => simp [Net.back,node,hh] at hs
    | forward e hh => simp [Net.forward,node,hh] at hs
    | right e j hh _ => simp [Net.right,node,hh] at hs
    | left e j hh hn =>
      simp [Net.left,p.basic_left] at hs
      simp [Net.left,node,hh] at hd
      simp only [Net.left] at hz
      have := hp.left j e hn
      exact ⟨hm,j,e,hs,hd,hh,hn,by omega⟩
  · rintro ⟨hm,j,e,rfl,rfl,hh,hn,hx⟩
    exact ⟨p.col_left s hl e,(adj_iff hp ht hl mask cut).mpr ⟨_,.left e j hh hn,
      by simp [Net.left,hx],p.basic_left s j,by simp [Net.left,node,hh]⟩,hm⟩

theorem row_right (g t : ℕ) :
    let f := freeze hp ht hl mask cut
    t ∈ f.row f.cols true g ↔ mask true t = false ∧
      ∃ (i : Fin r) (e : E), p.tag (.inl e) = g ∧ p.tag (s.b₁ i) = t ∧
      ¬matched s e ∧ s.A₁ i (.inl e) ≠ 0 ∧ y (s.b₁ i) = y (.inl e) := by
  intro f
  rw [show t ∈ f.row f.cols true g ↔ _ from f.mem_row _ _ _ _]
  simp only [Frozen.edge,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨_,he,hm⟩
    obtain ⟨a,ha,hz,hs,hd⟩ := (adj_iff hp ht hl mask cut).mp he
    cases ha with
    | back e hh => simp [Net.back,node,hh] at hs
    | forward e hh => simp [Net.forward,node,hh] at hs
    | left e j _ _ => simp [Net.left,p.basic_left] at hs
    | right e j hh hn =>
      simp [Net.right,node,hh] at hs
      simp [Net.right,p.basic_right] at hd
      simp only [Net.right] at hz
      have := hp.right j e hn
      exact ⟨hm,j,e,hs,hd,hh,hn,by omega⟩
  · rintro ⟨hm,j,e,rfl,rfl,hh,hn,hy⟩
    exact ⟨p.col_right s labels j,(adj_iff hp ht hl mask cut).mpr ⟨_,.right e j hh hn,
      by simp [Net.right,hy],by simp [Net.right,node,hh],p.basic_right s j⟩,hm⟩

theorem left_cell (i : Fin r) (e : E) :
    let f := freeze hp ht hl mask cut
    p.tag (.inl e) ∈ f.row f.cols false (p.tag (s.b₀ i)) ↔
      mask false (p.tag (.inl e)) = false ∧ ¬matched s e ∧
        s.A₀ i (.inl e) ≠ 0 ∧ x (s.b₀ i) = x (.inl e) := by
  intro f
  refine (row_left hp ht hl mask cut _ _).trans ?_
  constructor
  · rintro ⟨hm,j,a,hj,ha,hf,hn,he⟩
    have inj : Function.Injective s.b₀ := CommonBasis.injective ⟨s.left.basis,s.left.basis⟩
    obtain rfl := inj (p.inj hj)
    obtain rfl := Sum.inl.inj (p.inj ha)
    exact ⟨hm,hf,hn,he⟩
  · rintro ⟨hm,hf,hn,he⟩
    exact ⟨hm,i,e,rfl,rfl,hf,hn,he⟩

theorem right_cell (e : E) (i : Fin r) :
    let f := freeze hp ht hl mask cut
    p.tag (s.b₁ i) ∈ f.row f.cols true (p.tag (.inl e)) ↔
      mask true (p.tag (s.b₁ i)) = false ∧ ¬matched s e ∧
        s.A₁ i (.inl e) ≠ 0 ∧ y (s.b₁ i) = y (.inl e) := by
  intro f
  refine (row_right hp ht hl mask cut _ _).trans ?_
  constructor
  · rintro ⟨hm,j,a,ha,hj,hf,hn,he⟩
    have inj : Function.Injective s.b₁ := CommonBasis.injective ⟨s.right.basis,s.right.basis⟩
    obtain rfl := inj (p.inj hj)
    obtain rfl := Sum.inl.inj (p.inj ha)
    exact ⟨hm,hf,hn,he⟩
  · rintro ⟨hm,hf,hn,he⟩
    exact ⟨hm,i,e,rfl,rfl,hf,hn,he⟩

theorem first_visible (i : Bool) (g t : ℕ) (used : ℕ → Bool)
    (hf : let f := freeze hp ht hl mask cut
          (f.row f.cols i g).find? (fun j => !used j) = some t) :
    let f := freeze hp ht hl mask cut
    used t = false ∧ t ∈ f.row f.cols i g ∧
      ∀ u ∈ f.row f.cols i g, used u = false →
        p.t i u < p.t i t ∨ (p.t i t = p.t i u ∧ t ≤ u) := by
  intro f
  obtain ⟨hu,xs,ys,eq,none⟩ := List.find?_eq_some_iff_append.mp hf
  refine ⟨by simpa using hu, List.mem_of_find?_eq_some hf, ?_⟩
  intro u h hon
  have sorted := row_sorted hp ht hl mask cut i g
  dsimp only at sorted
  rw [eq] at h sorted
  rcases List.mem_append.mp h with h | h
  · have := none _ h
    simp [hon] at this
  · rcases List.mem_cons.mp h with h | h
    · subst u; simp
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 u h

end WMI.GX.Net.Priority

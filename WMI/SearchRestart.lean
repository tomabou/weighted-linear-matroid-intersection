import WMI.SearchSheet

/-!
# Resetting the live dictionaries at Double and after relabeling

A shadow singleton not in a basis receives a strict dummy key. It is
marked on the left; on the right it can never be entered. All ordinary
targets begin unmarked. This is a reset of the *existing* layout, not a
recomputation of any matrix inverse.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment

variable {E K F F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ top : ℕ}
variable {labels : List E} {fs₀ : List F₀} {fs₁ : List F₁}
variable {v₀ : Layout (E ⊕ Fin r) F₀ K r} {v₁ : Layout (E ⊕ Fin r) F₁ K r}

def floorAux (f : Fin r → ℤ) (xs : List (Fin r)) : ℤ :=
  xs.foldr (fun i b => min (f i) b) 0

theorem floorAux_le (f : Fin r → ℤ) {xs : List (Fin r)} {i : Fin r} (h : i ∈ xs) :
    floorAux f xs ≤ f i := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    rw [floorAux,List.foldr_cons]
    rcases List.mem_cons.mp h with h|h
    · subst j; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

def shadowPrice (v : Layout (E ⊕ Fin r) F K r) (x : Labels E r) :=
  floorAux (fun i => x (v.basic i)) (List.finRange r) - 1

omit [Field K] in
theorem shadow_lt (v : Layout (E ⊕ Fin r) F K r) (x : Labels E r) (i : Fin r) :
    shadowPrice v x < x (v.basic i) := by
  have h := floorAux_le (fun j => x (v.basic j)) (show i ∈ List.finRange r by simp)
  unfold shadowPrice
  omega

def resetLeft (p : Priority E r) (v : Layout (E ⊕ Fin r) F K r)
    (x : Labels E r) : Table (Fin r) F K :=
  ⟨v.grid,
   fun i => ⟨x (v.basic i),p.t false (p.tag (v.basic i)),false⟩,
   fun j => ⟨if (v.free j).isRight then shadowPrice v x else x (v.free j),
     p.t false (p.tag (v.free j)),(v.free j).isRight⟩⟩

def resetRight (p : Priority E r) (v : Layout (E ⊕ Fin r) F K r)
    (y : Labels E r) : Table F (Fin r) K :=
  ⟨v.grid.transpose,
   fun j => ⟨if (v.free j).isRight then -shadowPrice v y else -y (v.free j),
     p.t true (p.tag (v.free j)),(v.free j).isRight⟩,
   fun i => ⟨-y (v.basic i),p.t true (p.tag (v.basic i)),false⟩⟩

theorem resetLeft_valid (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hb : v₀.basic = s.b₀) (ha : v₀.A = s.A₀) : (p.resetLeft v₀ x).Valid := by
  intro i j hn
  change v₀.A i (v₀.free j) ≠ 0 at hn
  cases he : v₀.free j with
  | inl e =>
    rw [ha,he] at hn
    simp only [Ordered,resetLeft,hb,he,Sum.isRight_inl,Bool.false_eq_true,ite_false]
    exact ⟨hp.left i e hn,fun h => ⟨ht.left i e (left_free hb he) hn h,id⟩⟩
  | inr k =>
    have h := shadow_lt v₀ x i
    simp only [Ordered,resetLeft,he,Sum.isRight_inr,ite_true]
    exact ⟨h.le,fun e => False.elim (h.ne e.symm)⟩

theorem resetRight_valid (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hb : v₁.basic = s.b₁) (ha : v₁.A = s.A₁) : (p.resetRight v₁ y).Valid := by
  intro j i hn
  change v₁.A i (v₁.free j) ≠ 0 at hn
  cases he : v₁.free j with
  | inl e =>
    rw [ha,he] at hn
    simp only [Ordered,resetRight,hb,he,Sum.isRight_inl,Bool.false_eq_true,ite_false]
    exact ⟨neg_le_neg (hp.right i e hn),fun h =>
      ⟨ht.right i e (right_free hb he) hn (neg_inj.mp h).symm,id⟩⟩
  | inr k =>
    have h := neg_lt_neg (shadow_lt v₁ y i)
    simp only [Ordered,resetRight,he,Sum.isRight_inr,ite_true]
    exact ⟨h.le,fun e => False.elim (h.ne e.symm)⟩

def freshMask (p : Priority E r) (labels : List E) : Bool → ℕ → Bool
  | true,_ => false
  | false,g => ((p.lookup labels g).map Sum.isRight).getD false

def freshSheet (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (hc₀ : ∀ i, i ∈ fs₀) (hc₁ : ∀ i, i ∈ fs₁)
    (bound : ∀ i z, p.t i (p.tag z) ≤ top)
    (hb₀ : v₀.basic = s.b₀) (hb₁ : v₁.basic = s.b₁)
    (ha₀ : v₀.A = s.A₀) (ha₁ : v₁.A = s.A₁) (cut : ℕ) :
    Sheet p s x y Δ F₀ F₁ where
  v₀ := v₀
  v₁ := v₁
  b₀ := p.resetLeft v₀ x
  b₁ := p.resetRight v₁ y
  grid := by
    refine ⟨hb₀,hb₁,ha₀,ha₁,rfl,rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩
    · intro j e he; simp [resetLeft,he]
    · intro j e he; simp [resetRight,he]
  hp := hp
  ht := ht
  labels := labels
  hl := hl
  fs₀ := fs₀
  fs₁ := fs₁
  hc₀ := hc₀
  hc₁ := hc₁
  cut := cut
  top := top
  mask := p.freshMask labels
  bound₀ := fun j => bound false (v₀.free j)
  bound₁ := fun i => bound true (v₁.basic i)
  base₀ := fun _ => rfl
  base₁ := fun _ => rfl
  free₀ := fun _ => rfl
  free₁ := fun _ _ _ => rfl
  start₀ := by
    refine ⟨resetLeft_valid hp ht hb₀ ha₀,⟨by simp,by simp⟩,by simp,?_⟩
    intro j hu
    left
    simpa [freshMask,lookup_tag p hl,resetLeft] using hu
  start₁ := Table.start (resetRight_valid hp ht hb₁ ha₁)
  shadow := by intro j k he; simp [freshMask,lookup_tag p hl,he]
  root := fun _ _ _ => rfl
  left := fun _ _ _ _ => rfl
  right := by intro j e he _; simp [resetRight,he]

variable [DecidableEq E]

theorem fresh_visible (p : Priority E r) (hl : ∀ e, e ∈ labels)
    {v : V E r} (h : TightPath s x y v) :
    Visible p s x y (p.freshMask labels) v := by
  have hallow (a : Dist.Edge (V E r)) (ha : Arc s x y a) :
      allowed (p.freshMask labels) (p.node s a.dst) := by
    cases ha with
    | back e hm => simp [back,node,hm,allowed]
    | forward e hm => simp [forward,node,hm,allowed]
    | left e i hm hn => simp [Net.left,node,hm,allowed,freshMask,lookup_tag p hl]
    | right e i hm hn => simp only [Net.right,basic_right]; rfl
  induction h with
  | root i j he => exact .root i j he
  | step _ ha ih => exact .step ih ha (hallow _ ha)

/-- Input labels need only cover the ground set. Ranks use the first
position of a label even if an auxiliary inventory repeats it. -/
def first (r : ℕ) (hl : ∀ e, e ∈ labels) : Priority E r where
  tag := Sum.elim (fun e => labels.idxOf e) (fun i => labels.length + i.val)
  inj := by
    intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl ((List.idxOf_inj (hl a)).mp he)
      | inr b =>
        have hh := List.idxOf_lt_length_iff.mpr (hl a)
        change labels.idxOf a = labels.length + b.val at he
        omega
    | inr a =>
      cases b with
      | inl b =>
        have hh := List.idxOf_lt_length_iff.mpr (hl b)
        change labels.length + a.val = labels.idxOf b at he
        omega
      | inr b => exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel he))
  t side _ := if side then 0 else 1

theorem first_valid (c : Scale D₀ D₁) (hl : ∀ e, e ∈ labels) :
    (first r hl).Valid c.initial (doubled c.u c.q) (doubled c.v (c.q ∘ c.π)) := by
  constructor
  · intros; exact le_rfl
  · intros; exact le_rfl
  · rintro e ⟨i,hi⟩
    cases hi
  · intros; exact Nat.zero_lt_one

def firstSheet (c : Scale D₀ D₁) (hl : ∀ e, e ∈ labels) (cut : ℕ) :
    Sheet (first r hl) c.initial (doubled c.u c.q) (doubled c.v (c.q ∘ c.π)) 0 E E :=
  freshSheet (top:=1) (v₀:=Layout.initial c.A₀) (v₁:=Layout.initial c.A₁)
    c.initial_prices (first_valid c hl) hl hl hl
    (fun i _ => by cases i <;> simp [first]) rfl rfl rfl rfl cut

end WMI.GX.Net.Priority


import WMI.GXEdits
import WMI.SearchEdits
import WMI.GXRestore

/-!
# From the two frozen dictionaries to live playback

An epoch sheet consists only of the *input* slots, prices, static
priority order, unconsumed-target data and inventory. Both lane
programs run on the actual chronology returned by capped doubling.
Their admitted sources are derived from where those labels occurred.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ : ℕ}

structure Sheet (p : Priority E r) (s : c.At) (x y : Labels E r) (Δ : ℕ)
    (F₀ F₁ : Type) where
  v₀ : Layout (E ⊕ Fin r) F₀ K r
  v₁ : Layout (E ⊕ Fin r) F₁ K r
  b₀ : Table (Fin r) F₀ K
  b₁ : Table F₁ (Fin r) K
  grid : AtGrids s x y v₀ v₁ b₀ b₁
  hp : Prices c s x y Δ
  ht : p.Valid s x y
  labels : List E
  hl : ∀ e, e ∈ labels
  fs₀ : List F₀
  fs₁ : List F₁
  hc₀ : ∀ t, t ∈ fs₀
  hc₁ : ∀ t, t ∈ fs₁
  cut : ℕ
  top : ℕ
  mask : Bool → ℕ → Bool
  bound₀ : ∀ v, (b₀.tgt v).t ≤ top
  bound₁ : ∀ v, (b₁.tgt v).t ≤ top
  base₀ : ∀ i, (b₀.src i).t = p.t false (p.tag (v₀.basic i))
  base₁ : ∀ i, (b₁.tgt i).t = p.t true (p.tag (v₁.basic i))
  free₀ : ∀ j, (b₀.tgt j).t = p.t false (p.tag (v₀.free j))
  free₁ : ∀ j e, v₁.free j = .inl e → (b₁.src j).t = p.t true (p.tag (v₁.free j))
  start₀ : b₀.Front [] (fun j => mask false (p.tag (v₀.free j)))
  start₁ : b₁.Front [] (fun j => mask true (p.tag (v₁.basic j)))
  shadow : ∀ j k, v₀.free j = .inr k → mask false (p.tag (v₀.free j)) = true
  root : ∀ i k, v₀.basic i = .inr k → (b₀.src i).edited = false
  left : ∀ i e, v₀.basic i = .inl e → mask true (p.tag (.inl e)) = false →
    (b₀.src i).edited = false
  right : ∀ j e, v₁.free j = .inl e → mask false (p.tag (.inl e)) = false →
    (b₁.src j).edited = false

namespace Sheet
variable [DecidableEq E] [DecidableEq K] (q : Sheet p s x y Δ F₀ F₁)

def graph := freeze q.hp q.ht q.hl q.mask q.cut

def phase (cap : ℕ) (es : List Event) : Prop :=
  doubling r q.labels.length q.graph.dag (p.seeds s q.graph) [] [] = some (cap,es)

def lane₀ : Lane p q.graph q.b₀ where
  side := false
  ss := List.finRange r
  ts := q.fs₀
  sg i := p.tag (q.v₀.basic i)
  tg j := p.tag (q.v₀.free j)
  coverS := by simp
  coverT := q.hc₀
  injS := basic_inj p q.v₀
  injT := free_inj p q.v₀
  rows := leftSlots q.hp q.ht q.hl q.mask q.cut q.v₀ q.fs₀
  solo i := (q.v₀.basic i).isRight
  allowed _ := True
  srcRank := fun i _ => by rw [q.base₀]; rfl
  tgtRank := fun j => by rw [q.free₀]; rfl
  scans := fun i _ m => left_scan q.hp q.ht q.hl q.mask q.cut
    q.grid.left q.grid.mat₀ q.grid.slot₀ q.grid.key₀ q.grid.free₀ q.hc₀ i m

def lane₁ : Lane p q.graph q.b₁ where
  side := true
  ss := q.fs₁
  ts := List.finRange r
  sg j := p.tag (q.v₁.free j)
  tg i := p.tag (q.v₁.basic i)
  coverS := q.hc₁
  coverT := by simp
  injS := free_inj p q.v₁
  injT := basic_inj p q.v₁
  rows := rightCandidates q.hp q.ht q.hl q.mask q.cut q.v₁ q.b₁
  solo _ := false
  allowed j := ∃ e, q.v₁.free j = .inl e
  srcRank := by
    rintro j ⟨e,he⟩
    rw [q.free₁ j e he]
    rfl
  tgtRank := fun i => by rw [q.base₁]; rfl
  scans := by
    rintro j ⟨e,he⟩ m
    exact right_scan q.hp q.ht q.hl q.mask q.cut q.grid.right q.grid.mat₁
      q.grid.slot₁ q.grid.key₁ q.grid.free₁ j he m

theorem begin₀ : q.lane₀.Holds [] ([],[]) q.b₀ q.top := by
  apply Lane.start _ _ q.bound₀
  exact ⟨q.start₀,left_frozen q.hp q.ht q.hl q.mask q.cut q.grid.left q.grid.mat₀
    q.grid.slot₀ q.grid.key₀ q.grid.free₀ q.free₀ q.hc₀ _ (fun _ h => h) q.shadow⟩

theorem begin₁ : q.lane₁.Holds [] ([],[]) q.b₁ q.top := by
  apply Lane.start _ _ q.bound₁
  exact ⟨q.start₁,right_frozen q.hp q.ht q.hl q.mask q.cut q.grid.right q.grid.mat₁
    q.grid.slot₁ q.grid.key₁ q.grid.free₁ q.base₁ _ (fun _ h => h)⟩

variable {cap : ℕ} {es : List Event}
variable (hr : 0 < r) (run : q.phase cap es)
include hr run

theorem admissible₀ : q.lane₀.Admissible es := by
  intro g he
  obtain ⟨j,hj,how⟩ := left_enters q.hp q.ht q.hl q.mask q.cut hr run g he
  rw [←q.grid.left] at hj how
  refine ⟨j,hj,trivial,?_⟩
  rcases how with ⟨k,hk⟩ | ⟨⟨e,hu⟩,hf⟩
  · exact q.root j k hk
  · rw [hu] at hj
    exact q.left j e hu (hj.symm ▸ hf)

theorem admissible₁ : q.lane₁.Admissible es := by
  intro g he
  obtain ⟨e,he,free,_,vis⟩ := right_enters q.hp q.ht q.hl q.mask q.cut hr run g he
  obtain ⟨v,hv⟩ := q.v₁.labels.surjective (.inl e)
  cases v with
  | inl i =>
    exact False.elim (free (matched_right (i:=i) (by rw [←q.grid.right]; exact hv)))
  | inr j =>
    exact ⟨j,(congrArg p.tag hv).trans he,⟨e,hv⟩,q.right j e hv (he.symm ▸ vis)⟩

variable [DecidableEq F₀] [DecidableEq F₁]

omit hr run in
def after₀ (es : List Event) := q.lane₀.run q.top q.b₀ es

omit hr run in
def after₁ (es : List Event) := q.lane₁.run q.top q.b₁ es

theorem playback :
    ∃ t m, q.graph.Plays [] ([],[]) es t m ∧
      q.lane₀.Holds t m (q.after₀ es) (q.top + es.length) ∧
      q.lane₁.Holds t m (q.after₁ es) (q.top + es.length) ∧
      ((∃ e ∈ es, cost e = .win) → Stack.read [] es = .won t) ∧
      ((¬∃ e ∈ es, cost e = .win) → t = []) := by
  obtain ⟨t,m,h,win,done⟩ := doubling_play q.hp q.ht q.hl q.mask q.cut hr run
  exact ⟨t,m,h,q.begin₀.run h (q.admissible₀ hr run),
    q.begin₁.run h (q.admissible₁ hr run),win,done⟩

end Sheet
end WMI.GX.Net.Priority

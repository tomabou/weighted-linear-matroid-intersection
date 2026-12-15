import WMI.SearchScan

/-!
# Provenance of all activated sources

Every activated source in the chronological transcript, including those
which return unsuccessfully, is a left root or the mate of a target
which was unspent at the start of this epoch.
-/
namespace WMI.Search.Cut.Frozen
open Stack

def Enabled (f : Frozen) (root : Nat → Prop) : Node → Prop
  | .source i g =>
    (i = false ∧ root g) ∨ (f.mate (!i) g = true ∧ f.spent (!i) g = false)
  | .target i t => f.spent i t = false

variable {f : Frozen} {root : Nat → Prop} {vs : Seen} {es : List Event} {m n : Marks}
variable {v w : Node} {i : Bool} {g : Nat}

theorem Enabled.child (h : f.Enabled root v) (hw : w ∈ f.kids v) : f.Enabled root w := by
  cases v with
  | source i a =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    exact ((real_exchange ((f.mem_row _ _ _ _).mp ht).2).2)
  | target i t =>
    simp only [kids] at hw
    split at hw
    next hm =>
      obtain rfl := List.mem_singleton.mp hw
      exact .inr (by simp only [Bool.not_not]; exact ⟨hm,h⟩)
    next => cases hw

theorem Sweep.enabled (p : f.Sweep vs m es n) (h : ∀ v ∈ vs, f.Enabled root v)
    (he : Event.enter i g ∈ es) : f.Enabled root (.source i g) := by
  induction p with
  | nil => cases he
  | skip _ _ ih => exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) he
  | @hit v vs m u n body tail _ sub rest ih₁ ih₂ =>
    obtain ⟨hv,hvs⟩ := List.forall_mem_cons.mp h
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · cases v with
        | source k s =>
          simp [opening] at he
          obtain ⟨rfl,rfl⟩ := he
          exact hv
        | target k t => cases k <;> simp [opening] at he <;> split at he <;> simp at he
      · exact ih₁ (fun w hw => hv.child hw) he
    · exact ih₂ hvs (by simpa using he)

theorem Roots.enabled {ss : List Seed} (p : f.Roots ss m es n)
    (h : ∀ a ∈ ss, f.Enabled root (forget a.2)) (he : Event.enter i g ∈ es) :
    f.Enabled root (.source i g) := by
  induction p with
  | nil => cases he
  | next first _ ih =>
    obtain ⟨hv,hvs⟩ := List.forall_mem_cons.mp h
    rcases List.mem_cons.mp he with he | he
    · cases he
    · rcases List.mem_append.mp he with he | he
      · exact first.enabled (by simpa using hv) he
      · exact ih hvs he

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}
variable [DecidableEq E] [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem doubling_enters {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))
    (i : Bool) (g : ℕ) (he : Event.enter i g ∈ events) :
    let f := freeze hp ht hl mask cut
    (i = false ∧ ∃ j k, s.b₀ j = .inr k ∧ p.tag (.inr k) = g) ∨
      (f.mate (!i) g = true ∧ f.spent (!i) g = false) := by
  intro f
  have shape (a : Seed) (ha : a ∈ p.seeds s f) : ∃ v, a.2 = f.part v := by
    obtain ⟨v,hv,_⟩ := p.covers_seeds s labels f false a ha
    exact ⟨v,hv⟩
  have hu : f.Unsplit := split_order hp ht hl mask cut
  obtain ⟨_,tr⟩ := Frozen.reference_sweep hu _ shape [] []
  obtain ⟨_,eq,_⟩ := certified_doubling hr f.dag (p.seeds s f) [] []
    (inventory_bounds hp ht hl mask cut false) (inventory_bounds hp ht hl mask cut true)
  have hres : some (cap,events) = _ := result.symm.trans eq
  have hx := (Prod.mk.inj (Option.some.inj hres)).2
  subst events
  refine tr.enabled (root:=fun g => ∃ j k, s.b₀ j = .inr k ∧ p.tag (.inr k) = g)
    ?_ ((Frozen.answer_prefix _).subset he)
  rintro ⟨serial,v⟩ hv
  obtain ⟨j,k,hj,_,rfl⟩ := seed_shape hv
  simp only [forgot]
  exact .inl ⟨rfl,j,k,hj,rfl⟩

theorem left_enters {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))
    (g : ℕ) (he : Event.enter false g ∈ events) :
    ∃ j : Fin r, p.tag (s.b₀ j) = g ∧
      ((∃ k, s.b₀ j = .inr k) ∨ ((∃ e, s.b₀ j = .inl e) ∧ mask true g = false)) := by
  rcases doubling_enters hp ht hl mask cut hr result false g he with ⟨_,j,k,hj,hg⟩ | ⟨hm,hf⟩
  · exact ⟨j,by rwa [hj],.inl ⟨k,hj⟩⟩
  · obtain ⟨a,ha,_,hu,_⟩ := (adj_iff hp ht hl mask cut).mp hm
    cases ha with
    | back e h =>
      simp [Net.back,node,h] at hu
      obtain ⟨j,hj⟩ := h
      exact ⟨j,by rwa [hj],.inr ⟨⟨e,hj⟩,hf⟩⟩
    | forward e h => simp [Net.forward,node,h] at hu
    | left e i _ _ => simp [Net.left,p.basic_left] at hu
    | right e i h _ => simp [Net.right,node,h] at hu

theorem right_enters {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))
    (g : ℕ) (he : Event.enter true g ∈ events) :
    ∃ e, p.tag (.inl e) = g ∧ ¬ matched s e ∧ x (.inl e) + y (.inl e) = c.w e - 1 ∧
      mask false g = false := by
  rcases doubling_enters hp ht hl mask cut hr result true g he with ⟨h,_⟩ | ⟨hm,hf⟩
  · contradiction
  · obtain ⟨a,ha,hz,hu,_⟩ := (adj_iff hp ht hl mask cut).mp hm
    cases ha with
    | back e h => simp [Net.back,node,h] at hu
    | forward e h =>
      simp [Net.forward,node,h] at hu
      simp only [Net.forward] at hz
      have := hp.lower e
      exact ⟨e,hu,h,by omega,hf⟩
    | left e i _ _ => simp [Net.left,p.basic_left] at hu
    | right e i h _ => simp [Net.right,node,h] at hu

end WMI.GX.Net.Priority

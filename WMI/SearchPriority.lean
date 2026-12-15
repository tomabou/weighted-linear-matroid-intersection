import WMI.SearchEdits
import WMI.GXEdits

/-!
# Priorities after every failed call of an accepted trial

The clock is indexed by the actual transcript position. The twin returns
of a matched or eligible pair receive consecutive timestamps. A singleton
root is never retired. An ineligible target may retire alone and can
only increase its priority. Sorting uses the original injective label map.
-/
namespace WMI.Search.Cut.Frozen

theorem Plays.ret_target {f : Frozen} {s t : Seen} {m n : Marks} {es : List Event}
    {i : Bool} {g : Nat} (p : f.Plays s m es t n) (he : Event.ret (.target i g) ∈ es) :
    Node.target i g ∈ s ∨ ∃ a, g ∈ f.row f.cols i a := by
  induction p with
  | nil => cases he
  | cons a _ ih =>
    rcases List.mem_cons.mp he with h|h
    · subst_vars; cases a; simp
    · rcases ih h with hm|found
      · cases a with
        | marker => cases hm
        | enter => exact .inl (by simpa using hm)
        | expose _ scan =>
          rcases List.mem_cons.mp hm with hv|hprev
          · cases hv
            exact .inr ⟨_,List.mem_of_find?_eq_some scan⟩
          · exact .inl hprev
        | reject | win => exact .inl hm
        | pop => exact .inl (List.mem_cons_of_mem _ hm)
      · exact .inr found

theorem trim_sub (es : List Event) : trim es ⊆ es := by
  induction es with
  | nil => exact List.Subset.refl _
  | cons e es ih =>
    rw [trim]
    split
    · exact List.cons_subset_cons _ (List.nil_subset _)
    · exact List.cons_subset_cons _ ih

theorem avoids_append {e : Event} {xs ys : List Event}
    (hx : e ∉ trim xs) (hy : e ∉ trim ys) : e ∉ trim (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    rw [List.cons_append,trim]
    rw [trim] at hx
    split at hx <;> rename_i h
    · rwa [ite_eq_left h]
    · rw [ite_eq_right h]
      simp only [List.mem_cons,not_or] at hx ⊢
      exact ⟨hx.1,ih hx.2⟩

theorem Sweep.no_terminal_ret {f : Frozen} {xs : Seen} {m n : Marks} {es : List Event}
    {g : Nat} (p : f.Sweep xs m es n) (hm : f.mate true g = false) :
    Event.ret (.target true g) ∉ trim es := by
  induction p with
  | nil => exact by simp [trim]
  | skip _ _ ih => exact ih
  | @hit v vs m u n es tail _ _ _ ih₁ ih₂ =>
    by_cases he : v = .target true g
    · subst v
      simp [opening,hm,trim,cost]
    · apply avoids_append
      · exact avoids_append (fun h => no_return f _ _ (trim_sub _ h)) ih₁
      · simp [trim,cost,Ne.symm he,ih₂]

theorem Roots.no_terminal_ret {f : Frozen} {ss : List Seed} {m n : Marks} {es : List Event}
    {g : Nat} (p : f.Roots ss m es n) (hm : f.mate true g = false) :
    Event.ret (.target true g) ∉ trim es := by
  induction p with
  | nil => exact by simp [trim]
  | next first _ ih =>
    simpa only [trim,cost,reduceCtorEq,ite_false,List.mem_cons,false_or] using
      avoids_append (first.no_terminal_ret hm) ih

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut Augment

variable {E K F₀ F₁ : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}

def editedPriority (p : Priority E r) (top : ℕ) (es : List Event) : Priority E r where
  tag := p.tag
  inj := p.inj
  t i g :=
    if Event.ret (.target i g) ∈ es then top + es.idxOf (.ret (.target i g))
    else if Event.ret (.source i g) ∈ es ∧ ¬∃ j, p.tag (.inr j) = g
    then top + es.idxOf (.ret (.source i g)) else p.t i g

def stamp (top : ℕ) (es : List Event) (v : Node) (n : ℕ) :=
  if .ret v ∈ es then top + es.idxOf (.ret v) else n

theorem retKey.t (top : ℕ) (es : List Event) (v : Node) (w : Key) :
    (retKey top es v w).t = stamp top es v w.t := by
  unfold stamp retKey
  split <;> rfl

theorem stamp.bound (top : ℕ) (es : List Event) (v : Node) {n : ℕ} (h : n ≤ top) :
    stamp top es v n ≤ top + es.length := by
  unfold stamp
  split
  next he => exact Nat.add_le_add_left (List.idxOf_lt_length_iff.mpr he).le _
  next => omega

theorem edit_bound (p : Priority E r) (top : ℕ) (es : List Event) (i : Bool) (g : ℕ)
    (h : p.t i g ≤ top) : (p.editedPriority top es).t i g ≤ top + es.length := by
  unfold editedPriority
  simp only
  split
  next he => exact Nat.add_le_add_left (List.idxOf_lt_length_iff.mpr he).le _
  next =>
    split
    next he => exact Nat.add_le_add_left (List.idxOf_lt_length_iff.mpr he.1).le _
    next => omega

variable [DecidableEq E] [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)
variable {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))

include hr result

theorem timed_source {i : Bool} {g : ℕ} (h : Event.ret (.source i g) ∈ events) :
    (i = false ∧ ∃ j k, s.b₀ j = .inr k ∧ p.tag (.inr k) = g) ∨
      ((freeze hp ht hl mask cut).mate (!i) g = true ∧ mask (!i) g = false) := by
  obtain ⟨_,_,play,_⟩ := doubling_play hp ht hl mask cut hr result
  exact doubling_enters hp ht hl mask cut hr result i g
    ((play.ret_enter h).resolve_left (by simp))

theorem no_left_target (j : Fin r) :
    Event.ret (.target false (p.tag (s.b₀ j))) ∉ events := by
  intro h
  obtain ⟨_,_,play,_⟩ := doubling_play hp ht hl mask cut hr result
  obtain ⟨a,ha⟩ := (play.ret_target h).resolve_left (by simp)
  obtain ⟨_,_,e,_,he,hf,_⟩ := (row_left hp ht hl mask cut _ _).mp ha
  exact hf ⟨j,(p.inj he).symm⟩

theorem no_right_target {e : E} (hf : ¬matched s e) :
    Event.ret (.target true (p.tag (.inl e))) ∉ events := by
  intro h
  obtain ⟨_,_,play,_⟩ := doubling_play hp ht hl mask cut hr result
  obtain ⟨a,ha⟩ := (play.ret_target h).resolve_left (by simp)
  obtain ⟨_,j,_,_,he,_⟩ := (row_right hp ht hl mask cut _ _).mp ha
  exact hf (matched_right (i:=j) (p.inj he))

theorem no_left_source {e : E} (hf : ¬matched s e) :
    Event.ret (.source false (p.tag (.inl e))) ∉ events := by
  intro h
  obtain ⟨_,_,play,_⟩ := doubling_play hp ht hl mask cut hr result
  obtain ⟨j,hj,_⟩ := left_enters hp ht hl mask cut hr result _
    ((play.ret_enter h).resolve_left (by simp))
  exact hf ⟨j,p.inj hj⟩

theorem no_right_source (j : Fin r) :
    Event.ret (.source true (p.tag (s.b₁ j))) ∉ events := by
  intro h
  obtain ⟨_,_,play,_⟩ := doubling_play hp ht hl mask cut hr result
  obtain ⟨_,he,hf,_⟩ := right_enters hp ht hl mask cut hr result _
    ((play.ret_enter h).resolve_left (by simp))
  exact hf (matched_right (i:=j) (p.inj he).symm)

theorem stamp_left_basic (top : ℕ) (j : Fin r) :
    let g := p.tag (s.b₀ j)
    (p.editedPriority top events).t false g =
      if (s.b₀ j).isRight then p.t false g else stamp top events (.source false g) (p.t false g) := by
  have hn := no_left_target hp ht hl mask cut hr result j
  simp only [editedPriority,ite_eq_right hn]
  cases he : s.b₀ j <;> simp [p.inj.eq_iff,stamp]

theorem stamp_left_free (top : ℕ) {e : E} (hf : ¬ matched s e) :
    let g := p.tag (.inl e)
    (p.editedPriority top events).t false g = stamp top events (.target false g) (p.t false g) := by
  simp [editedPriority,no_left_source hp ht hl mask cut hr result hf,stamp]

theorem stamp_right_basic (top : ℕ) (j : Fin r) :
    let g := p.tag (s.b₁ j)
    (p.editedPriority top events).t true g = stamp top events (.target true g) (p.t true g) := by
  simp [editedPriority,no_right_source hp ht hl mask cut hr result j,stamp]

theorem stamp_right_free (top : ℕ) {e : E} (hf : ¬ matched s e) :
    let g := p.tag (.inl e)
    (p.editedPriority top events).t true g = stamp top events (.source true g) (p.t true g) := by
  simp [editedPriority,no_right_target hp ht hl mask cut hr result hf,p.inj.eq_iff,stamp]

theorem doubling_no_terminal_ret (k : Fin r) :
    Event.ret (.target true (p.tag (.inr k))) ∉ events := by
  obtain ⟨_,_,tr,_,eq⟩ := doubling_whole hp ht hl mask cut hr result
  rw [eq]
  apply tr.no_terminal_ret
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨a,ha,_,hs,_⟩ := (adj_iff hp ht hl mask cut).mp h
  cases ha with
  | back e hm => simp [Net.back,node,hm] at hs; cases p.inj hs
  | forward e hm => simp [Net.forward,node,hm] at hs
  | left e i _ _ => simp [Net.left,p.basic_left] at hs
  | right e i hm _ => simp [Net.right,node,hm] at hs

theorem return_times {i : Bool} {g : ℕ}
    (hm : (freeze hp ht hl mask cut).mate i g = true)
    (h : Event.ret (.source (!i) g) ∈ events) :
    events.idxOf (.ret (.source (!i) g)) + 1 = events.idxOf (.ret (.target i g)) := by
  obtain ⟨pre,suf,eq⟩ := doubling_returns hp ht hl mask cut hr result hm (.inl h)
  let a := Node.source (!i) g
  let b := Node.target i g
  have h₁ : events = pre ++ .ret a :: .ret b :: suf := by simp [eq,a,b]
  have h₂ : events = (pre ++ [.ret a]) ++ .ret b :: suf := by simp [h₁]
  have ha := (Frozen.once_no_repeat (doubling_once hp ht hl mask cut hr result a) h₁).1
  have hb := (Frozen.once_no_repeat (doubling_once hp ht hl mask cut hr result b) h₂).1
  have hb' : Event.ret b ∉ pre := fun h => hb (List.mem_append_left _ h)
  change events.idxOf (.ret a) + 1 = events.idxOf (.ret b)
  rw [h₁,List.idxOf_append_of_notMem ha,List.idxOf_append_of_notMem hb',
    List.idxOf_cons_self,List.idxOf_cons_ne _ (by simp [a,b]),List.idxOf_cons_self]

end WMI.GX.Net.Priority

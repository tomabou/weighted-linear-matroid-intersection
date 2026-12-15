import WMI.SearchOrigin

/-!
# Return pairing and timestamps in the full chronological traversal

A matched edge is entered from a unique target. Within a frozen epoch,
if its target returns, the mate source's return is the immediately
preceding event. This is an undirected implication: neither return can
occur alone. Every return event occurs at most once.
-/
namespace WMI.Search.Cut.Frozen
open Stack

variable {f : Frozen} {m u n : Marks} {xs ys : Seen} {es tail : List Event}
variable {i : Bool} {g : Nat} {ss : List Seed} {v : Node}

theorem no_return (f : Frozen) (a v : Node) : Event.ret v ∉ opening f.mate a := by
  cases a with
  | source => simp [opening]
  | target k t => cases he : f.mate k t <;> cases k <;> simp [opening,he]

def flag (f : Frozen) (m : Marks) (v : Node) : Nat := if f.Was m v then 1 else 0

theorem Sweep.retCount (h : f.Sweep xs m es n) (v : Node) :
    es.count (.ret v) + f.flag m v = f.flag n v := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | @hit w ws m u n body tail fresh sub rest ih₁ ih₂ =>
    rw [List.count_append,List.count_append,List.count_eq_zero_of_not_mem (no_return f w v),
      List.count_cons]
    have hj : f.flag (f.mark m w) v = f.flag m v + if (Event.ret w == .ret v) then 1 else 0 := by
      by_cases he : w = v
      · subst w; simp [flag,fresh,was_mark]
      · simp [flag,was_mark,he,Ne.symm he]
    omega

theorem Roots.retCount (h : f.Roots ss m es n) (v : Node) :
    es.count (.ret v) + f.flag m v = f.flag n v := by
  induction h with
  | nil => simp
  | next first _ ih =>
    rw [List.count_cons,List.count_append]
    have := first.retCount v
    simp only [beq_iff_eq,reduceCtorEq,ite_false]
    omega

theorem Roots.once (h : f.Roots ss m es n) (v : Node) : es.count (.ret v) ≤ 1 := by
  have he := h.retCount v
  unfold flag at he
  split at he <;> split at he <;> omega

/-- Abstract pairs of adjacent returns interspersed with unrelated events. -/
inductive Blocks (a b : Node) : List Event → Prop
  | nil : Blocks a b []
  | quiet {e : Event} {es : List Event} (ha : e ≠ .ret a) (hb : e ≠ .ret b)
      (rest : Blocks a b es) : Blocks a b (e::es)
  | pair {es : List Event} (rest : Blocks a b es) :
      Blocks a b (.ret a :: .ret b :: es)

variable {a b : Node}

theorem Blocks.append (h : Blocks a b es) (h' : Blocks a b tail) :
    Blocks a b (es ++ tail) := by
  induction h with
  | nil => exact h'
  | quiet ha hb _ ih => exact .quiet ha hb ih
  | pair _ ih => exact .pair ih

theorem Blocks.of_none (ha : Event.ret a ∉ es) (hb : Event.ret b ∉ es) : Blocks a b es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    simp only [List.mem_cons,not_or] at ha hb
    exact .quiet (Ne.symm ha.1) (Ne.symm hb.1) (ih ha.2 hb.2)

theorem Blocks.paired (h : Blocks a b es) (hf : Event.ret a ∈ es ∨ Event.ret b ∈ es) :
    ∃ pre suf, es = pre ++ [.ret a,.ret b] ++ suf := by
  induction h with
  | nil => simp at hf
  | @quiet e es ha hb _ ih =>
    simp [Ne.symm ha,Ne.symm hb] at hf
    obtain ⟨l,r,he⟩ := ih hf
    exact ⟨e::l,r,by simp [he]⟩
  | pair => exact ⟨[],_,rfl⟩

def trim : List Event → List Event
  | [] => []
  | e::es => e :: (if cost e = .win then [] else trim es)

theorem trim_ticks (ts : List Tick) : trim (ts.map Tick.event) = answer ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.map_cons,trim,ih,answer,total]

theorem Blocks.stop (h : Blocks a b es) : Blocks a b (trim es) := by
  induction h with
  | nil => exact .nil
  | quiet ha hb _ ih =>
    rw [trim]
    apply Blocks.quiet ha hb
    split
    · exact .nil
    · exact ih
  | pair _ ih => exact .pair ih

def Linked (f : Frozen) (m : Marks) (a b : Node) := f.Was m a → f.Was m b

def Ready (f : Frozen) (m : Marks) (a b : Node) (xs : Seen) :=
  a ∈ xs → xs = [a] ∧ f.Was m b ∧ ¬ f.Was m a

theorem child_unique {w : Node} (h : Node.source (!i) g ∈ f.kids w) :
    w = .target i g := by
  cases w with
  | source j t => simp [kids] at h
  | target j t =>
    simp only [kids] at h
    split at h
    · simp at h; obtain ⟨rfl,rfl⟩ := h; rfl
    · cases h

theorem Sweep.blocks (p : f.Sweep xs m es n)
    (e : f.mate i g = true)
    (link : f.Linked m (.source (!i) g) (.target i g))
    (ready : f.Ready m (.source (!i) g) (.target i g) xs) :
    f.Linked n (.source (!i) g) (.target i g) ∧
    Blocks (.source (!i) g) (.target i g)
      (es ++ if Node.source (!i) g ∈ xs then [.ret (.target i g)] else []) := by
  induction p with
  | nil => exact ⟨link,by simp; exact .nil⟩
  | @skip w ws m n es seen rest ih =>
    have no : Node.source (!i) g ∉ w::ws := by
      intro ha
      obtain ⟨he,_,hn⟩ := ready ha
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact hn seen
    have ns : Node.source (!i) g ∉ ws := fun h => no (List.mem_cons_of_mem _ h)
    simpa only [ite_eq_right no,ite_eq_right ns] using ih link (fun h => False.elim (ns h))
  | @hit w ws m u n body tail fresh sub rest ih₁ ih₂ =>
    have markLink : f.Linked (f.mark m w) (.source (!i) g) (.target i g) := by
      intro h
      rw [was_mark] at h ⊢
      rcases h with he|hx
      · exact .inr (ready (List.mem_cons.mpr (.inl he))).2.1
      · exact .inr (link hx)
    have childReady : f.Ready (f.mark m w) (.source (!i) g) (.target i g) (f.kids w) := by
      intro hw
      obtain rfl := child_unique hw
      exact ⟨by simp [kids,e], (f.was_mark _ _ _).mpr (.inl rfl),
        by simp [was_mark]; exact fun h => fresh (link h)⟩
    have ns : Node.source (!i) g ∉ ws := by
      intro h
      obtain ⟨he,_⟩ := ready (List.mem_cons_of_mem _ h)
      obtain ⟨_,rfl⟩ := List.cons.inj he
      cases h
    obtain ⟨lu,h₁⟩ := ih₁ markLink childReady
    obtain ⟨ln,h₂⟩ := ih₂ lu (fun h => False.elim (ns h))
    simp only [ite_eq_right ns,List.append_nil] at h₂
    refine ⟨ln,?_⟩
    have op : Blocks (.source (!i) g) (.target i g) (opening f.mate w) :=
      .of_none (no_return _ _ _) (no_return _ _ _)
    by_cases hw : w = .target i g
    · subst w
      have hc : Node.source (!i) g ∈ f.kids (.target i g) := by simp [kids,e]
      rw [ite_eq_left hc] at h₁
      simpa [ns,List.append_assoc] using op.append (h₁.append h₂)
    · have hc : Node.source (!i) g ∉ f.kids w := fun h => hw (child_unique h)
      rw [ite_eq_right hc,List.append_nil] at h₁
      by_cases hv : w = .source (!i) g
      · subst w
        have hw' := (ready (List.mem_cons_self ..)).1
        obtain ⟨_,rfl⟩ := List.cons.inj hw'
        cases rest
        simpa [List.append_assoc] using op.append (h₁.append (.pair .nil))
      · have ret := Blocks.quiet (e:=.ret w) (by simpa using hv) (by simpa using hw) h₂
        simpa [ns,Ne.symm hv,List.append_assoc] using op.append (h₁.append ret)

theorem Roots.blocks (p : f.Roots ss m es n) (e : f.mate i g = true)
    (link : f.Linked m (.source (!i) g) (.target i g))
    (none : ∀ a ∈ ss, forget a.2 ≠ .source (!i) g) :
    Blocks (.source (!i) g) (.target i g) es := by
  induction p with
  | nil => exact .nil
  | @next serial v ss m u n body tail first _ ih =>
    obtain ⟨hv,hs⟩ := List.forall_mem_cons.mp none
    have hn : Node.source (!i) g ∉ [forget v] := by simpa using Ne.symm hv
    obtain ⟨hlink,hb⟩ := first.blocks e link (fun h => False.elim (hn h))
    rw [ite_eq_right hn,List.append_nil] at hb
    exact .quiet (by simp) (by simp) (hb.append (ih hlink hs))

theorem Plays.ret_enter {s t : Seen} (p : f.Plays s m es t n)
    (he : Event.ret (.source i g) ∈ es) :
    Node.source i g ∈ s ∨ Event.enter i g ∈ es := by
  induction p with
  | nil => cases he
  | cons step _ ih =>
    rcases List.mem_cons.mp he with h|h
    · subst_vars
      cases step; simp
    · rcases ih h with hl|hr
      · cases step <;> simp at hl ⊢ <;> grind
      · exact .inr (List.mem_cons_of_mem _ hr)

theorem once_no_repeat (h : es.count (.ret v) ≤ 1)
    {pre suf : List Event} (e : es = pre ++ .ret v :: suf) :
    Event.ret v ∉ pre ∧ Event.ret v ∉ suf := by
  rw [e,List.count_append,List.count_cons_self] at h
  rw [← List.count_eq_zero,← List.count_eq_zero]
  omega

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}
variable [DecidableEq E] [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem not_mate_seed {i : Bool} {g : ℕ}
    (hm : (freeze hp ht hl mask cut).mate i g = true) :
    let f := freeze hp ht hl mask cut
    ∀ a ∈ p.seeds s f, Stack.forget a.2 ≠ .source (!i) g := by
  rintro f ⟨serial,v⟩ hv
  obtain ⟨j,k,_,_,rfl⟩ := seed_shape hv
  simp only [forgot]
  intro he
  obtain ⟨hi,hg⟩ := Node.source.inj he
  obtain ⟨a,ha,_,hu,hv⟩ := (adj_iff hp ht hl mask cut).mp hm
  rw [← hi,← hg] at hv
  cases ha with
  | back e h =>
    simp [Net.back,node,h] at hv
    cases p.inj hv
  | forward e h => simp [Net.forward,node,h] at hv
  | left e j _ _ => simp [Net.left,p.basic_left] at hu
  | right e j h _ => simp [Net.right,node,h] at hu

variable {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events))

include hr result

theorem doubling_whole :
    let f := freeze hp ht hl mask cut
    ∃ es n, f.Roots (p.seeds s f) ([],[]) es n ∧ events <+: es ∧ events = Frozen.trim es := by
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
  exact ⟨_,_,tr,Frozen.answer_prefix _,(Frozen.trim_ticks _).symm⟩

theorem doubling_once (v : Node) : events.count (.ret v) ≤ 1 := by
  obtain ⟨_,_,tr,he,_⟩ := doubling_whole hp ht hl mask cut hr result
  exact (he.sublist.count_le _).trans (tr.once v)

theorem doubling_returns {i : Bool} {g : ℕ}
    (hm : (freeze hp ht hl mask cut).mate i g = true)
    (h : Event.ret (.source (!i) g) ∈ events ∨ Event.ret (.target i g) ∈ events) :
    ∃ pre suf, events = pre ++ [.ret (.source (!i) g), .ret (.target i g)] ++ suf := by
  obtain ⟨_,_,tr,_,eq⟩ := doubling_whole hp ht hl mask cut hr result
  have full := tr.blocks hm (by simp [Frozen.Linked,Frozen.Was])
    (not_mate_seed hp ht hl mask cut hm)
  exact Frozen.Blocks.paired (eq.symm ▸ full.stop) h

theorem doubling_pop_iff {i : Bool} {g : ℕ}
    (hm : (freeze hp ht hl mask cut).mate i g = true) :
    Event.ret (.source (!i) g) ∈ events ↔ Event.ret (.target i g) ∈ events := by
  constructor
  · intro h
    obtain ⟨pre,suf,he⟩ := doubling_returns hp ht hl mask cut hr result hm (.inl h)
    simp [he]
  · intro h
    obtain ⟨pre,suf,he⟩ := doubling_returns hp ht hl mask cut hr result hm (.inr h)
    simp [he]

theorem doubling_ineligible {g : ℕ} (hm : (freeze hp ht hl mask cut).mate false g = false) :
    Event.ret (.source true g) ∉ events := by
  intro he
  obtain ⟨_,_,play,_⟩ := doubling_play hp ht hl mask cut hr result
  have enter := (play.ret_enter he).resolve_left (by simp)
  rcases doubling_enters hp ht hl mask cut hr result true g enter with ⟨h,_⟩|⟨h,_⟩
  · contradiction
  · simp [hm] at h

end WMI.GX.Net.Priority

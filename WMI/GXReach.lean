import WMI.FrozenSearch

/-!
# Reachability in the actual split epoch

On empty initial visited sets the exhaustive reference is closed under
local children and all cross queries. If any terminal is reachable, the
first-success prefix accepted by the clipped recursive search contains a
success (not necessarily that particular terminal).
-/

namespace WMI.Search.Reach

variable {α β : Type}

structure Closed (kids : Node → Seen) (emit : Node → List α) (s : Seen)
    (res : List α × Seen) : Prop where
  mono : s ⊆ res.2
  children : ∀ v ∈ res.2, v ∉ s → kids v ⊆ res.2
  emits : ∀ v ∈ res.2, v ∉ s → emit v ⊆ res.1

variable {kids : Node → Seen} {emit : Node → List α} {s : Seen}

theorem Closed.empty (s : Seen) (xs : List α) : Closed kids emit s (xs,s) :=
  ⟨List.Subset.refl _, fun _ h hn => False.elim (hn h), fun _ h hn => False.elim (hn h)⟩

theorem Closed.join {a b : List α × Seen} (ha : Closed kids emit s a)
    (hb : Closed kids emit a.2 b) : Closed kids emit s (a.1 ++ b.1, b.2) := by
  refine ⟨ha.mono.trans hb.mono, ?_, ?_⟩
  · intro v hv hn
    by_cases h : v ∈ a.2
    · exact (ha.children v h hn).trans hb.mono
    · exact hb.children v hv h
  · intro v hv hn e he
    apply List.mem_append.mpr
    by_cases h : v ∈ a.2
    · exact Or.inl (ha.emits v h hn he)
    · exact Or.inr (hb.emits v hv h he)

theorem forest_done (xs : List β) (f : β → Tree α) (name : β → Node)
    (ih : ∀ x s, Closed kids emit s (scan (f x) s) ∧ name x ∈ (scan (f x) s).2)
    (s : Seen) :
    Closed kids emit s (scan (forest f xs) s) ∧
      ∀ x ∈ xs, name x ∈ (scan (forest f xs) s).2 := by
  induction xs generalizing s with
  | nil => exact ⟨Closed.empty _ _, by simp⟩
  | cons x xs ip =>
    obtain ⟨hx,hm⟩ := ih x s
    obtain ⟨ht,hs⟩ := ip (scan (f x) s).2
    refine ⟨hx.join ht, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · subst v; exact ht.mono hm
    · exact hs v h

theorem guarded {v : Node} {pre post : List α} {mid : Tree α}
    (h : Closed kids emit (v::s) (scan mid (v::s)))
    (hk : kids v ⊆ (scan mid (v::s)).2) (he : emit v ⊆ pre ++ post) :
    let t := Tree.guard v (.seq (forest Tree.emit pre) (.seq mid (forest Tree.emit post)))
    Closed kids emit s (scan t s) ∧ v ∈ (scan t s).2 := by
  dsimp only
  rw [scan]
  split
  next hv => exact ⟨Closed.empty _ _,hv⟩
  next hv =>
    simp only [scan, scan_forest]
    refine ⟨⟨(List.subset_cons_of_subset v (List.Subset.refl s)).trans h.mono, ?_, ?_⟩,
      h.mono (by simp)⟩
    · intro u hu hn
      by_cases hvu : u = v
      · subst u; exact hk
      · exact h.children u hu (by simp [hvu,hn])
    · intro u hu hn x hx
      by_cases hvu : u = v
      · subst u
        rcases List.mem_append.mp (he hx) with hp|hp
        · exact List.mem_append.mpr (.inl hp)
        · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hp)))
      · exact List.mem_append.mpr (.inr (List.mem_append.mpr
          (.inl (h.emits u hu (by simp [hvu,hn]) hx))))

def lowEmits (g : DAG) := opening (fun i t => (g.lowMate i t).isSome)

theorem low_done (g : DAG) (v : Node) (s : Seen) :
    Closed g.lowChildren (lowEmits g) s (scan (visit (lowBody g) v) s) ∧
      v ∈ (scan (visit (lowBody g) v) s).2 := by
  induction v using lowBody.induct g generalizing s with
  | case1 v ih =>
    let f := fun w : {w // w ∈ g.lowChildren v} => visit (lowBody g) w.val
    have hf := forest_done (g.lowChildren v).attach f Subtype.val ih (v::s)
    have hk : g.lowChildren v ⊆ (scan (forest f (g.lowChildren v).attach) (v::s)).2 :=
      fun w hw => hf.2 ⟨w,hw⟩ (by simp)
    have he : lowEmits g v ⊆ lowEmits g v ++ [.ret v] :=
      fun _ h => List.mem_append.mpr (.inl h)
    have hw := guarded hf.1 hk he
    rw [visit, lowBody.eq_1]
    simpa only [forest, scan, List.append_nil, visit, lowEmits, f] using hw

def highEmits (g : DAG) (v : Node) :=
  (opening (fun i t => (g.highMate i t).isSome) v).map Packet.frame ++ g.queries v

theorem high_done (g : DAG) (v : Node) (s : Seen) :
    Closed g.highChildren (highEmits g) s (scan (highTree g v) s) ∧
      v ∈ (scan (highTree g v) s).2 := by
  induction v using highTree.induct g generalizing s with
  | case1 v ih =>
    let f := fun w : {w // w ∈ g.highChildren v} => highTree g w.val
    have hf := forest_done (g.highChildren v).attach f Subtype.val ih (v::s)
    have hk : g.highChildren v ⊆ (scan (forest f (g.highChildren v).attach) (v::s)).2 :=
      fun w hw => hf.2 ⟨w,hw⟩ (by simp)
    let pre := (opening (fun i t => (g.highMate i t).isSome) v).map Packet.frame
    have he : highEmits g v ⊆ pre ++ (g.queries v ++ [.frame (.ret v)]) := by
      intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact List.mem_append.mpr (.inl h)
      · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))
    have hw := guarded hf.1 hk he
    have hm (xs : List Event) :
        forest (fun e => Tree.emit (Packet.frame e)) xs =
          forest Tree.emit (xs.map Packet.frame) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [forest, List.map_cons, ih]
    rw [highTree.eq_1, hm]
    simpa only [scan, scan_forest, pre, f] using hw


def highResult (g : DAG) (seeds : List Seed) :=
  scan (forest (seedPlan g) seeds) []

def tokens (g : DAG) (seeds : List Seed) :=
  (highResult g seeds).1.flatMap (Packet.tokens (table g.columns g.support))

def out (g : DAG) (seeds : List Seed) :=
  splice (lowBody g) [] (tokens g seeds)

theorem reference_eq (g : DAG) (seeds : List Seed) :
    reference g seeds [] [] = (out g seeds).1 := by
  rw [reference,split_exact,scan_materialize]
  rfl

theorem seed_done (g : DAG) (ss : List Seed) (s : Seen) :
    let z := scan (forest (seedPlan g) ss) s
    Closed g.highChildren (highEmits g) s z ∧
      (∀ i v, (i,Sum.inl v) ∈ ss → v ∈ z.2) ∧
      (∀ i v, (i,Sum.inr v) ∈ ss → Packet.seed v ∈ z.1) := by
  induction ss generalizing s with
  | nil => exact ⟨Closed.empty _ _, by simp, by simp⟩
  | cons a ss ih =>
    rcases a with ⟨i,u|u⟩
    · obtain ⟨ha,hm⟩ := high_done g u s
      obtain ⟨ht,hh,hl⟩ := ih (scan (highTree g u) s).2
      have h₀ : Closed g.highChildren (highEmits g) s (scan (seedPlan g (i,.inl u)) s) :=
        (Closed.empty s [Packet.frame (.marker i)]).join ha
      refine ⟨h₀.join ht, ?_, ?_⟩
      · intro j v hv
        rcases List.mem_cons.mp hv with he | he
        · cases he; exact ht.mono hm
        · exact hh j v he
      · intro j v hv
        rcases List.mem_cons.mp hv with he | he
        · cases he
        · exact List.mem_append.mpr (.inr (hl j v he))
    · obtain ⟨ht,hh,hl⟩ := ih s
      have h₀ : Closed g.highChildren (highEmits g) s (scan (seedPlan g (i,.inr u)) s) :=
        Closed.empty s [Packet.frame (.marker i), Packet.seed u]
      refine ⟨h₀.join ht, ?_, ?_⟩
      · intro j v hv
        rcases List.mem_cons.mp hv with he | he
        · cases he
        · exact hh j v he
      · intro j v hv
        rcases List.mem_cons.mp hv with he | he
        · cases he; exact List.mem_append.mpr (.inl (by simp [seedPlan,scan]))
        · exact List.mem_append.mpr (.inr (hl j v he))

def lowTicks (g : DAG) (v : Node) : List Tick := (lowEmits g v).map Tick.low

theorem lift_low (g : DAG) (v : Node) (s : Seen) :
    let u := scan (visit (lowBody g) v) s
    Closed g.lowChildren (lowTicks g) s (u.1.map Tick.low,u.2) ∧ v ∈ u.2 := by
  obtain ⟨h,hv⟩ := low_done g v s
  refine ⟨⟨h.mono, h.children, ?_⟩,hv⟩
  intro w hw hn t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  exact List.mem_map.mpr ⟨_,h.emits w hw hn he,rfl⟩

def calls : Token → Seen
  | .keep _ => []
  | .plain v | .cross v => [v]

theorem splice_done (g : DAG) (xs : List Token) (s : Seen) :
    let z := splice (lowBody g) s xs
    Closed g.lowChildren (lowTicks g) s z ∧
      (∀ e, Token.keep e ∈ xs → Tick.high e ∈ z.1) ∧
      (∀ a ∈ xs, calls a ⊆ z.2) := by
  induction xs generalizing s with
  | nil => exact ⟨Closed.empty _ _, by simp, by simp⟩
  | cons a xs ih =>
    have step : Closed g.lowChildren (lowTicks g) s (expand (lowBody g) s a) ∧
        (∀ e, a = .keep e → Tick.high e ∈ (expand (lowBody g) s a).1) ∧
        calls a ⊆ (expand (lowBody g) s a).2 := by
      cases a with
      | keep e => exact ⟨Closed.empty _ _, by simp [expand], by simp [calls]⟩
      | plain v | cross v =>
        have hv := lift_low g v s
        exact ⟨hv.1,by simp, fun _ hx => List.mem_singleton.mp hx ▸ hv.2⟩
    obtain ⟨h,hk,hc⟩ := ih (expand (lowBody g) s a).2
    refine ⟨step.1.join h, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with hx|hx
      · exact List.mem_append.mpr (.inl (step.2.1 _ hx.symm))
      · exact List.mem_append.mpr (.inr (hk _ hx))
    · intro b hb
      rcases List.mem_cons.mp hb with hx|hx
      · subst b; exact step.2.2.trans h.mono
      · exact hc _ hx

def cross (g : DAG) (u v : Node) : Prop :=
  ∃ p ∈ g.queries u, ∃ t ∈ p.tokens (table g.columns g.support), v ∈ calls t

inductive Path (g : DAG) (ss : List Seed) : Node ⊕ Node → Prop
  | seed (serial : Nat) (v : Node ⊕ Node) (h : (serial,v) ∈ ss) : Path g ss v
  | high (u v : Node) (h : Path g ss (.inl u)) (e : v ∈ g.highChildren u) : Path g ss (.inl v)
  | low (u v : Node) (h : Path g ss (.inr u)) (e : v ∈ g.lowChildren u) : Path g ss (.inr v)
  | cut (u v : Node) (h : Path g ss (.inl u)) (e : cross g u v) : Path g ss (.inr v)

def visited (g : DAG) (ss : List Seed) : Node ⊕ Node → Prop
  | .inl v => v ∈ (highResult g ss).2
  | .inr v => v ∈ (out g ss).2

theorem Path.marked {g : DAG} {ss : List Seed} {v : Node ⊕ Node}
    (h : Path g ss v) : visited g ss v := by
  obtain ⟨hh,hs,hl⟩ := seed_done g ss []
  obtain ⟨hf,_,hc⟩ := splice_done g (tokens g ss) []
  induction h with
  | seed i v hm =>
    cases v with
    | inl u => exact hs i u hm
    | inr u =>
      have ht : Token.plain u ∈ tokens g ss :=
        List.mem_flatMap.mpr ⟨_,hl i u hm, by simp [Packet.tokens]⟩
      exact hc _ ht (by simp [calls])
  | high u v _ he ih => exact hh.children _ ih (by simp) he
  | low u v _ he ih => exact hf.children _ ih (by simp) he
  | cut u v _ he ih =>
    obtain ⟨p,hp,t,ht,hv⟩ := he
    have hₚ : p ∈ (highResult g ss).1 := hh.emits u ih (by simp) (List.mem_append.mpr (.inr hp))
    exact hc t (List.mem_flatMap.mpr ⟨p,hₚ,ht⟩) hv

def Terminal (g : DAG) : Node ⊕ Node → Prop
  | .inl (.target true t) => g.highMate true t = none
  | .inr (.target true t) => g.lowMate true t = none
  | _ => False

theorem Path.win {g : DAG} {ss : List Seed} {v : Node ⊕ Node}
    (h : Path g ss v) (ht : Terminal g v) : ∃ t ∈ reference g ss [] [], total t = .win := by
  have hv := h.marked
  rw [reference_eq]
  rcases v with u|u <;> rcases u with ⟨i,j⟩ | ⟨i,j⟩ <;> cases i <;>
    simp only [Terminal] at ht <;> try contradiction
  · have hh := (seed_done g ss []).1
    have he : Packet.frame (.success j) ∈ (highResult g ss).1 :=
      hh.emits _ hv (by simp) (by simp [highEmits,opening,ht])
    have hk : Token.keep (.success j) ∈ tokens g ss :=
      List.mem_flatMap.mpr ⟨_,he,by simp [Packet.tokens]⟩
    exact ⟨_,(splice_done g (tokens g ss) []).2.1 _ hk,rfl⟩
  · have hf := (splice_done g (tokens g ss) []).1
    have he : Tick.low (.success j) ∈ (out g ss).1 :=
      hf.emits _ hv (by simp) (by simp [lowTicks,lowEmits,opening,ht])
    exact ⟨_, he,rfl⟩

theorem answer_win (xs : List Tick) (h : ∃ t ∈ xs, total t = .win) :
    ∃ e ∈ answer xs, cost e = .win := by
  induction xs with
  | nil => simp at h
  | cons t ts ih =>
    rw [answer]
    by_cases ht : total t = .win
    · exact ⟨t.event,by simp,ht⟩
    · rw [ite_eq_right ht]
      obtain ⟨u,hu,he⟩ := h
      rcases List.mem_cons.mp hu with hx|hx
      · subst u; exact False.elim (ht he)
      · obtain ⟨e,hm,hw⟩ := ih ⟨u,hx,he⟩
        exact ⟨e,List.mem_cons_of_mem _ hm,hw⟩

theorem Path.doubling_win {g : DAG} {ss : List Seed} {v : Node ⊕ Node} {r n : Nat}
    (h : Path g ss v) (ht : Terminal g v) (hr : 0 < r)
    (ha : quantity false (reference g ss [] []) ≤ r)
    (hb : quantity true (reference g ss [] []) ≤ n) :
    ∃ cap events, doubling r n g ss [] [] = some (cap,events) ∧
      ∃ e ∈ events, cost e = .win := by
  obtain ⟨cap,hc,_⟩ := certified_doubling hr g ss [] [] ha hb
  exact ⟨cap, _,hc,answer_win _ (h.win ht)⟩

end WMI.Search.Reach


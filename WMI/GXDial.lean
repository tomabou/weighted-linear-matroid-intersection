import WMI.GXDistance

/-!
# Saturated integer buckets

The distance value (H) denotes the sentinel: only keys strictly
below it are enqueued. An unsettled vertex also has label (H).
A request contains no distance field: its bucket is the distance.
Every source scan emits at most one request per outgoing edge. We
deliberately permit stale duplicates, which take a single pop to skip.
-/

namespace WMI.GX.Dist.Dial
variable {V : Type}

abbrev Queue (V : Type) := ℕ → List V

def push (H : ℕ) (q : Queue V) (k : ℕ) (v : V) : Queue V :=
  if k < H then Function.update q k (v :: q k) else q

def offer (H : ℕ) (q : Queue V) (k : ℕ) (es : List (Edge V)) : Queue V :=
  es.foldl (fun a e => push H a (k + min H e.len) e.dst) q

def start (H : ℕ) (a : V → ℕ) (vs : List V) : Queue V :=
  vs.foldl (fun q v => push H q (a v) v) (fun _ => [])

variable {a d : V → ℕ} {es fs : List (Edge V)} {H t i k : ℕ} {q : Queue V} {v : V}

theorem mem_push : v ∈ push H q k u i ↔ v ∈ q i ∨ (i = k ∧ k < H ∧ v = u) := by
  unfold push
  by_cases hh : k < H
  · rw [ite_eq_left hh]
    by_cases hi : i = k
    · subst i; simp [hh,or_comm]
    · simp [hi]
  · simp [hh]

theorem mem_offer : v ∈ offer H q k fs i ↔
    v ∈ q i ∨ ∃ e ∈ fs, e.dst = v ∧ i = k + e.len ∧ i < H := by
  induction fs generalizing q with
  | nil => simp [offer]
  | cons e fs ih =>
    change v ∈ offer H (push H q (k + min H e.len) e.dst) k fs i ↔ _
    rw [ih,mem_push,or_assoc,List.exists_mem_cons_iff]
    have hz : i = k + min H e.len ∧ k + min H e.len < H ∧ v = e.dst ↔
        e.dst = v ∧ i = k + e.len ∧ i < H := by
      constructor
      · rintro ⟨hi,hh,rfl⟩; exact ⟨rfl,by omega,by omega⟩
      · rintro ⟨rfl,hi,hh⟩; exact ⟨by omega,by omega,rfl⟩
    rw [hz]

theorem mem_start {vs : List V} : v ∈ start H a vs i ↔ v ∈ vs ∧ i = a v ∧ i < H := by
  induction vs using List.reverseRecOn with
  | nil => simp [start]
  | append_singleton xs u ih =>
    simp only [start,List.foldl_append,List.foldl_cons,List.foldl_nil,mem_push] at ih ⊢
    rw [ih,List.mem_append,List.mem_singleton]
    constructor
    · rintro (⟨hv,hi,hh⟩|⟨hi,hh,rfl⟩)
      · exact ⟨.inl hv,hi,hh⟩
      · exact ⟨.inr rfl,hi,by omega⟩
    · rintro ⟨hv,hi,hh⟩
      rcases hv with hv|rfl
      · exact .inl ⟨hv,hi,hh⟩
      · exact .inr ⟨hi,by omega,rfl⟩

structure State (V : Type) where
  time : ℕ
  label : V → ℕ
  queue : Queue V

def Pending (s : State V) (H : ℕ) (v : V) (k : ℕ) : Prop :=
  s.time ≤ k ∧ k < H ∧ v ∈ s.queue k

def Bound (s : State V) (H : ℕ) (v : V) (k : ℕ) : Prop :=
  s.label v ≤ k ∨ Pending s H v k

structure Valid (H : ℕ) (a : V → ℕ) (es : List (Edge V)) (s : State V) : Prop where
  range : s.time ≤ H
  done : ∀ v, s.label v = H ∨ s.label v ≤ s.time
  source : ∀ v, s.label v < H → Path a es v (s.label v)
  path : ∀ v k, Pending s H v k → Path a es v k
  initial : ∀ v, Bound s H v (a v)
  edge : ∀ e ∈ es, Bound s H e.dst (s.label e.src + e.len)

variable {s : State V}

theorem initialized {vs : List V} (cover : ∀ v, v ∈ vs) :
    Valid H a es ⟨0,fun _ => H,start H a vs⟩ where
  range := Nat.zero_le _
  done _ := .inl rfl
  source _ h := (Nat.lt_irrefl _ h).elim
  path v k h := (mem_start.mp h.2.2).2.1.symm ▸ Path.init v
  initial v := by
    by_cases hh : a v < H
    · exact .inr ⟨Nat.zero_le _,hh,mem_start.mpr ⟨cover v,rfl,hh⟩⟩
    · exact .inl (le_of_not_gt hh)
  edge e _ := .inl (Nat.le_add_right _ _)

theorem Valid.le (h : Valid H a es s) (v : V) : s.label v ≤ H :=
  (h.done v).elim le_of_eq (fun z => z.trans h.range)

theorem Valid.close (h : Valid H a es s) (atEnd : H ≤ s.time) (ha : ∀ v, a v ≤ H) :
    Minimum a es s.label := by
  have hb : ∀ v k, Bound s H v k → s.label v ≤ k := by
    rintro v k (he|⟨h₁,h₂,_⟩)
    · exact he
    · omega
  constructor
  · intro v
    have hi := hb _ _ (h.initial v)
    rcases lt_or_ge (s.label v) H with hv|hv
    · exact h.source v hv
    · have he := le_antisymm hi ((ha v).trans hv)
      rw [he]
      exact .init v
  · intro v k hp
    induction hp with
    | init v => exact hb _ _ (h.initial v)
    | @step v k e he hs _ ih =>
      have hd := hb _ _ (h.edge e he)
      rw [hs] at hd
      exact hd.trans (Nat.add_le_add_right ih _)

theorem Valid.empty (h : Valid H a es s) (ht : s.time < H) (hq : s.queue s.time = []) :
    Valid H a es {s with time := s.time + 1} := by
  have hb : ∀ v k, Bound s H v k → Bound {s with time := s.time+1} H v k := by
    rintro v k (he|⟨h₁,h₂,hv⟩)
    · exact .inl he
    · have hn : k ≠ s.time := by rintro rfl; simp [hq] at hv
      exact .inr ⟨by dsimp; omega,h₂,hv⟩
  exact ⟨ht,fun v => (h.done v).imp_right (fun z => Nat.le_succ_of_le z),h.source,
    fun v k z => h.path v k ⟨Nat.le_of_succ_le z.1,z.2⟩,
    fun v => hb _ _ (h.initial v),fun e he => hb _ _ (h.edge e he)⟩

def pop (s : State V) (xs : List V) := {s with queue := Function.update s.queue s.time xs}

variable {xs : List V} {u : V}

theorem pending_pop (hp : s.queue s.time = u::xs) :
    Pending s H v k ↔ Pending (pop s xs) H v k ∨ (s.time = k ∧ k < H ∧ v = u) := by
  by_cases he : k = s.time
  · subst k
    simp [Pending,pop,hp]
    tauto
  · simp [Pending,pop,Function.update_of_ne he,Ne.symm he]

theorem Valid.stale (h : Valid H a es s) (hp : s.queue s.time = u::xs)
    (hu : s.label u < H) : Valid H a es (pop s xs) := by
  have hb : ∀ v k, Bound s H v k → Bound (pop s xs) H v k := by
    rintro v k (he|hv)
    · exact .inl he
    · rcases (pending_pop hp).mp hv with hz|⟨rfl,_,rfl⟩
      · exact .inr hz
      · exact .inl ((h.done _).resolve_left (ne_of_lt hu))
  exact ⟨h.range,h.done,h.source,fun v k z => h.path _ _ ((pending_pop hp).mpr (.inl z)),
    fun v => hb _ _ (h.initial v),fun e he => hb _ _ (h.edge e he)⟩

variable [DecidableEq V]

def settle (s : State V) (H : ℕ) (u : V) (xs : List V) (fs : List (Edge V)) : State V :=
  ⟨s.time, Function.update s.label u s.time, offer H (pop s xs).queue s.time fs⟩

def Row (es : List (Edge V)) (u : V) (fs : List (Edge V)) : Prop :=
  ∀ e, e ∈ fs ↔ e ∈ es ∧ e.src = u

theorem Valid.settle (h : Valid H a es s) (hp : s.queue s.time = u::xs)
    (hu : ¬s.label u < H) (ht : s.time < H) (hf : Row es u fs) :
    Valid H a es (Dial.settle s H u xs fs) := by
  let t := Dial.settle s H u xs fs
  have visit : t.label u = s.time := by simp [t,Dial.settle]
  have keep (v : V) (hv : v ≠ u) : t.label v = s.label v := by simp [t,Dial.settle,hv]
  have mono (v : V) : t.label v ≤ s.label v := by
    by_cases hv : v = u
    · rw [hv,visit]; omega
    · rw [keep v hv]
  have path : Path a es u s.time := h.path _ _ ⟨le_rfl,ht,by simp [hp]⟩
  have old (v : V) (k : ℕ) (hd : Bound s H v k) : Bound t H v k := by
    rcases hd with hd|hd
    · exact .inl ((mono _).trans hd)
    · rcases (pending_pop hp).mp hd with z|⟨rfl,_,rfl⟩
      · exact .inr ⟨z.1,z.2.1,mem_offer.mpr (.inl z.2.2)⟩
      · exact .inl visit.le
  change Valid H a es t
  refine ⟨h.range,?_,?_,?_,fun v => old _ _ (h.initial v),?_⟩
  · intro v
    by_cases hv : v = u
    · rw [hv,visit]; exact .inr le_rfl
    · rw [keep v hv]; exact h.done v
  · intro v
    by_cases hv : v = u
    · rw [hv,visit]; exact fun _ => path
    · rw [keep v hv]; exact h.source v
  · rintro v k ⟨lo,hi,hmem⟩
    rcases mem_offer.mp hmem with hv|⟨e,he,rfl,rfl,_⟩
    · exact h.path _ _ ((pending_pop hp).mpr (.inl ⟨lo,hi,hv⟩))
    · exact .step e ((hf _).mp he).1 ((hf _).mp he).2 path
  · intro e he
    by_cases hv : e.src = u
    · rw [hv,visit]
      by_cases hi : s.time + e.len < H
      · exact .inr ⟨Nat.le_add_right _ _,hi,
          mem_offer.mpr (.inr ⟨e,(hf _).mpr ⟨he,hv⟩,rfl,rfl,hi⟩)⟩
      · exact .inl ((mono _).trans ((h.le _).trans (le_of_not_gt hi)))
    · rw [keep _ hv]; exact old _ _ (h.edge e he)

abbrev Adjacency (V : Type) := V → List (Edge V)

def tick (H : ℕ) (adj : Adjacency V) (s : State V) : ℕ × State V :=
  match s.queue s.time with
  | [] => (1,{s with time := s.time + 1})
  | u::xs =>
    if s.label u < H then (1,pop s xs)
    else (1+(adj u).length,settle s H u xs (adj u))

def loop (H : ℕ) (adj : Adjacency V) : ℕ → State V → ℕ × State V
  | 0,s => (0,s)
  | fuel+1,s =>
    if s.time < H then
      let act := tick H adj s
      let rest := loop H adj fuel act.2
      (act.1+rest.1,rest.2)
    else (0,s)

variable {adj : Adjacency V}

theorem Valid.tick (h : Valid H a es s) (ht : s.time < H) (hrow : ∀ v, Row es v (adj v)) :
    Valid H a es (Dial.tick H adj s).2 := by
  unfold Dial.tick
  cases hp : s.queue s.time with
  | nil => exact h.empty ht hp
  | cons u xs =>
    dsimp only
    split
    next hu => exact h.stale hp hu
    next hu => exact h.settle hp hu ht (hrow u)

end WMI.GX.Dist.Dial

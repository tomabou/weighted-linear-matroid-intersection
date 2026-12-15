import WMI.CostActualPrices

/-!
# Raw receipt length and priority clock are bounded by actual visits

The pool is the frozen target columns, their potential mate sources and
the roots. A simple cardinality increases on every genuine first entry.
Markers are paid separately for every enumerated root, including every
redundant dark prefix. Hence clock offsets and compressed Hungarian
reprioritizations fit as naturals as well as the signed prices.
-/
namespace WMI.Search.Cut.Frozen
open Stack Finset
noncomputable section

variable {f : Frozen} {m n u : Marks} {xs : Seen} {es : List Event} {ss : List Seed}

def Pool (f : Frozen) (ss : List Seed) : List Node :=
  ss.map (fun a => forget a.2) ++ (f.cols ++ f.cols.map fun v =>
    match v with
    | .target i t => .source (!i) t
    | .source i t => .source i t)

theorem pool_size : (Pool f ss).length = ss.length+2*f.cols.length := by simp [Pool];omega

theorem seed_pool {a : Seed} (ha : a ∈ ss) : forget a.2 ∈ Pool f ss := by
  unfold Pool
  exact List.mem_append_left _ (List.mem_map_of_mem ha)

theorem kids_pool
    (sourceRoots : ∀ a ∈ ss, ∃ g, forget a.2 = .source false g) {v w : Node} (hv : v ∈ Pool f ss) (hw : w ∈ f.kids v) :
    w ∈ Pool f ss := by
  cases v with
  | source i g =>
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    have h := (f.mem_row f.cols i g t).mp ht
    exact List.mem_append_right _ (List.mem_append_left _ h.1)
  | target i g =>
    have hc : Node.target i g ∈ f.cols := by
      unfold Pool at hv
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨a,ha,he⟩ := List.mem_map.mp h
        obtain ⟨g,hg⟩ := sourceRoots a ha
        rw [hg] at he
        cases he
      · rcases List.mem_append.mp h with h | h
        · exact h
        · obtain ⟨v,hv,hv'⟩ := List.mem_map.mp h
          cases v <;> cases hv'
    change w ∈ (if f.mate i g then [.source (!i) g] else []) at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hc,rfl⟩))
    · simp at hw

def seenCount (f : Frozen) (pool : Finset Node) (m : Marks) : ℕ :=
  (pool.filter (f.Was m)).card

theorem seenCount_mark {v : Node} {pool : Finset Node} (hv : v ∈ pool) (hf : ¬f.Was m v) :
    seenCount f pool (f.mark m v) = seenCount f pool m + 1 := by
  have he : pool.filter (f.Was (f.mark m v)) = insert v (pool.filter (f.Was m)) := by
    ext w
    rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_filter,f.was_mark]
    by_cases h : w=v
    · subst w; simp [hv]
    · simp [h]
  unfold seenCount
  rw [he,Finset.card_insert_of_notMem]
  exact fun h => hf (Finset.mem_filter.mp h).2

theorem Sweep.event_bound {pool : Finset Node} (h : f.Sweep xs m es n)
    (present : ∀ v ∈ xs, v ∈ pool)
    (closed : ∀ v ∈ pool, ∀ w ∈ f.kids v, w ∈ pool) :
    es.length + 3*seenCount f pool m ≤ 3*seenCount f pool n := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih (fun v hv => present v (List.mem_cons_of_mem _ hv))
  | @hit v vs m u n es tail hf sub rest ih₁ ih₂ =>
    have hv := present v List.mem_cons_self
    have h₁ := ih₁ (closed v hv)
    have h₂ := ih₂ (fun w hw => present w (List.mem_cons_of_mem _ hw))
    have hlen : (opening f.mate v).length ≤ 2 := by
      cases v <;> simp [opening]
      split_ifs <;> simp
    rw [seenCount_mark hv hf] at h₁
    simp only [List.length_append,List.length_cons]
    omega

theorem Roots.event_bound {pool : Finset Node} (h : f.Roots ss m es n)
    (present : ∀ z ∈ ss, forget z.2 ∈ pool)
    (closed : ∀ v ∈ pool, ∀ w ∈ f.kids v, w ∈ pool) :
    es.length + 3*seenCount f pool m ≤ ss.length + 3*seenCount f pool n := by
  induction h with
  | nil => simp
  | next one rest ih =>
    rw [List.forall_mem_cons] at present
    have h₁ := one.event_bound (fun v hv => (List.mem_singleton.mp hv).symm ▸ present.1) closed
    have h₂ := ih present.2
    simp only [List.length_cons,List.length_append]
    omega

theorem Roots.raw_bound (h : f.Roots ss ([],[]) es n)
    (sourceRoots : ∀ a ∈ ss, ∃ g, forget a.2 = .source false g) :
    es.length ≤ 4*ss.length+6*f.cols.length := by
  have h₀ := h.event_bound (pool:=(Pool f ss).toFinset)
    (fun z hz => List.mem_toFinset.mpr (seed_pool hz))
    (fun v hv w hw => List.mem_toFinset.mpr (kids_pool sourceRoots (List.mem_toFinset.mp hv) hw))
  have h₁ : seenCount f (Pool f ss).toFinset n ≤ (Pool f ss).toFinset.card :=
    Finset.card_filter_le _ _
  have h₂ := List.toFinset_card_le (Pool f ss)
  rw [pool_size] at h₂
  omega

theorem trim_short (xs : List Event) : (trim xs).length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [trim]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

end
end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Cost
noncomputable section

variable {E K F₀ F₁ : Type} [Field K] {r w : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁]
variable {a b out : Stage c F₀ F₁} {tape : List (Receipt c F₀ F₁)} {cap : ℕ} {es : List Event}

def eventMax (r w : ℕ) := 10*r+6*w
def priorityMax (r w : ℕ) := 2*(w+r)+r*(eventMax r w+1)

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem receipt_size (h : a.dispatch = some (cap,es)) (hr : 0 < r) :
    es.length ≤ eventMax r a.q.labels.length := by
  obtain ⟨cap',events,h',_,he,_⟩ := a.total hr
  have pair := Option.some.inj (h.symm.trans h')
  have eq : es = events := congrArg Prod.snd pair
  rw [eq,he,←Frozen.trim_ticks]
  let seeds := a.p.seeds a.state a.q.graph
  have ht (z : Seed) (hz : z ∈ seeds) : ∃ g, Stack.forget z.2 = .source false g := by
    obtain ⟨i,hi,hj⟩ := List.mem_filterMap.mp hz
    generalize hs : a.state.b₀ i = v at hj
    cases v with
    | inl => simp at hj
    | inr j =>
      obtain rfl := Option.some.inj hj
      exact ⟨_,forgot _ _⟩
  have hs : seeds.length ≤ r := by
    exact (List.length_filterMap_le _ _).trans (by simp)
  have hc : a.q.graph.cols.length ≤ a.q.labels.length+r := by
    change (a.p.columns a.state a.q.labels).length ≤ _
    unfold columns
    rw [(List.mergeSort_perm _ _).length_eq]
    exact (List.dedup_sublist _).length_le.trans (by simp)
  have hf : ∀ z ∈ seeds, ∃ v, z.2 = a.q.graph.part v := by
    intro z hz
    obtain ⟨v,hv,_⟩ := a.p.covers_seeds a.state a.q.labels a.q.graph false z hz
    exact ⟨v,hv⟩
  obtain ⟨m,sweep⟩ := Frozen.reference_sweep (split_order a.q.hp a.q.ht a.q.hl a.q.mask a.q.cut) seeds hf [] []
  have hraw := sweep.raw_bound ht
  change (a.entry.tape.map Tick.event).length ≤ 4*seeds.length+6*a.q.graph.cols.length at hraw
  exact (Frozen.trim_short _).trans (by unfold eventMax;omega)

private theorem Commit.word_effect (h : a.Commit b cap es) :
    b.q.top = a.q.top+es.length+1 ∧ b.q.labels = a.q.labels := by
  obtain ⟨_,_,ps,_,marks,_,_,_,_,_,hl,_,_,_,ht,_⟩ := h
  exact ⟨ht,hl⟩

variable [Fintype E]

omit [DecidableEq F₀] [DecidableEq F₁] in
private theorem Restart.word_effect (h : a.Restart b cap es) :
    b.q.top = 2*(a.q.labels.length+r) ∧ b.q.labels = a.q.labels := by
  obtain ⟨_,_,D,_,_,_,_,_,_,_,_,_,_,_,hl,_,_,_,ht,_⟩ := h
  exact ⟨ht,hl⟩

def ClockEnvelope (a : Stage c F₀ F₁) (w : ℕ) : Prop :=
  a.q.top ≤ 2*(w+r)+(r-a.state.deficit)*(eventMax r w+1) ∧
  a.state.deficit ≤ r ∧ a.q.labels.length ≤ w

omit [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E] in
theorem ClockEnvelope.bound (h : a.ClockEnvelope w) : a.q.top ≤ priorityMax r w := by
  unfold priorityMax
  exact h.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)

omit [Fintype E] in
theorem Commit.top_bound (step : a.Commit b cap es) (h : a.ClockEnvelope w) (hr : 0 < r) :
    b.ClockEnvelope w := by
  obtain ⟨h₁,h₂⟩ := step.word_effect
  have hd := step.same_delta.1
  have hr' : b.state.deficit ≤ r := by have := h.2.1;omega
  have hd' : r-b.state.deficit=(r-a.state.deficit)+1 := by have := h.2.1;omega
  have hlen := (receipt_size step.1 hr).trans
    (show eventMax r a.q.labels.length ≤ eventMax r w from by unfold eventMax; have := h.2.2;omega)
  refine ⟨?_,hr',by rw [h₂];exact h.2.2⟩
  rw [h₁,hd',Nat.add_mul,Nat.one_mul]
  have := h.1
  omega

omit [DecidableEq F₀] [DecidableEq F₁] in
theorem Restart.top_bound (step : a.Restart b cap es) (h : a.ClockEnvelope w) :
    b.ClockEnvelope w := by
  obtain ⟨h₁,h₂⟩ := step.word_effect
  have hd : b.state.deficit = a.state.deficit := congrArg Boundary.deficit step.effects.1
  refine ⟨?_,by rw [hd];exact h.2.1,by rw [h₂];exact h.2.2⟩
  rw [h₁]
  have := h.2.2
  omega

theorem Journey.top_bound (h : a.Journey tape out) (hr : 0 < r) (ha : a.ClockEnvelope w) :
    out.ClockEnvelope w ∧ ∀ z ∈ tape, z.1.ClockEnvelope w := by
  induction h with
  | finish => exact ⟨ha,by simp⟩
  | direct step _ ih =>
    obtain ⟨ho,ht⟩ := ih (step.top_bound ha hr)
    exact ⟨ho,by simpa [ha] using ht⟩
  | adjust miss step _ ih =>
    have hb := miss.top_bound ha
    obtain ⟨ho,ht⟩ := ih (step.top_bound hb hr)
    exact ⟨ho,by simpa [ha,hb] using ht⟩

omit [DecidableEq K] [Fintype E] in
theorem boot_clock {labels : List E} (hl : ∀ e, e ∈ labels) (cut : ℕ)
    (hwidth : labels.length ≤ w) (hr : 0 < r) : (boot c hl cut).ClockEnvelope w := by
  have htop : (boot c hl cut).q.top = 1 := rfl
  have hdef : (boot c hl cut).state.deficit = r := c.initial_deficit
  refine ⟨?_,hdef.le,hwidth⟩
  rw [htop]
  omega

omit [DecidableEq E] [DecidableEq K] [DecidableEq F₀] [DecidableEq F₁] [Fintype E] in
/-- Both the absolute priority clock and the doubled keys used for
ranking fit under the same original-dimension scratch exponent as the
price envelope. This includes the temporary event-index span before
the next reprioritization compresses priorities. -/
theorem natural_bound {N : ℕ} (hr : 0 < r) (hn : r ≤ N) (hw : w ≤ N+r) :
    2*(priorityMax r w+eventMax r w+1)+1 ≤ (N+2)^6 := by
  have h₀ : eventMax r w ≤ 22*N := by unfold eventMax;omega
  have h₁ : priorityMax r w ≤ 22*N^2+7*N := by
    have hmul := Nat.mul_le_mul hn (Nat.add_le_add_right h₀ 1)
    unfold priorityMax
    nlinarith
  have hp : 81 ≤ (N+2)^4 := (by decide : 81 ≤ 3^4).trans (Nat.pow_le_pow_left (by omega) _)
  have hmul := Nat.mul_le_mul_right ((N+2)^2) hp
  rw [← Nat.pow_add] at hmul
  exact (show 2*(priorityMax r w+eventMax r w+1)+1 ≤ 81*(N+2)^2 by nlinarith).trans hmul

omit [DecidableEq F₀] [DecidableEq F₁] [Fintype E] in
theorem native_priority {N expo bits : ℕ} (hr : 0 < r) (hn : r ≤ N) (hw : w ≤ N+r)
    (hexp : 6 ≤ expo) (hspace : (N+2)^expo < 2^bits)
    (ha : a.ClockEnvelope w) (run : a.dispatch = some (cap,es)) :
    2*(a.q.top+es.length+1)+1 < 2^bits ∧
      ∀ side z, 2*(a.p.t side (a.p.tag z))+1 < 2^bits := by
  have h₀ := ha.bound
  have h₁ := (receipt_size run hr).trans (show eventMax r a.q.labels.length ≤ eventMax r w by
    unfold eventMax;have := ha.2.2;omega)
  have h₂ := natural_bound hr hn hw
  have h₃ := (Nat.pow_le_pow_right (by omega : 0 < N+2) hexp).trans_lt hspace
  have h₄ : 2*(a.q.top+es.length+1)+1 < 2^bits := by omega
  refine ⟨h₄,fun side z => ?_⟩
  have h₅ := a.bound side z
  omega

end
end WMI.GX.Net.Priority.Stage


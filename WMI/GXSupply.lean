import WMI.GXBridge
import WMI.SearchBound

/-!
# Source inventories for the actual network

The rank cut partitions a single inventory. Left sources are basic slots;
right sources are permanent labels. Counts for the fresh successful search
are derived from the graph, rather than assumed of the output trace.
-/

namespace WMI.Search.Cut.Frozen

def upper (f : Frozen) (pool : Seen) : Seen :=
  pool.filter (fun v => decide (f.cut ≤ f.rank v))

def lower (f : Frozen) (pool : Seen) : Seen :=
  pool.filter (fun v => decide (f.rank v < f.cut))

theorem inventory (f : Frozen) (pool : Seen) :
    (f.upper pool).length + (f.lower pool).length = pool.length := by
  induction pool with
  | nil => rfl
  | cons a as ih =>
    by_cases h : f.cut ≤ f.rank a
    · simp [upper,lower,h,Nat.not_lt_of_ge h] at ih ⊢
      omega
    · simp [upper,lower,h,Nat.lt_of_not_ge h] at ih ⊢
      omega

def supply (f : Frozen) (side : Bool) (pool : Seen) (ss : List Seed)
    (mates : ∀ i t, f.mate i t = true → Covers side pool (.source (!i) t))
    (starts : ∀ s ∈ ss, ∃ v, s.2 = f.part v ∧ Covers side pool v) :
    Supply f.dag ss side where
  high := f.upper pool
  low := f.lower pool
  higher := by
    intro u v hv hv'
    cases u with
    | source _ _ =>
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
      cases hv'
    | target i t =>
      by_cases hm : f.mate i t = true
      · by_cases hh : f.cut ≤ f.rank (.source (!i) t)
        · simp [dag,graph,Graph.highChildren,hm,hh] at hv
          subst v
          exact List.mem_filter.mpr ⟨mates i t hm hv',decide_eq_true hh⟩
        · simp [dag,graph,Graph.highChildren,hm,hh] at hv
      · simp [dag,graph,Graph.highChildren,hm] at hv
  lower := by
    intro u v hv hv'
    cases u with
    | source _ _ =>
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
      cases hv'
    | target i t =>
      by_cases hm : f.mate i t = true ∧ f.rank (.source (!i) t) < f.cut
      · simp only [dag,graph,Graph.lowChildren,ite_eq_left hm,List.mem_singleton] at hv
        subst v
        exact List.mem_filter.mpr ⟨mates i t hm.1 hv',decide_eq_true hm.2⟩
      · simp only [dag,graph,Graph.lowChildren,ite_eq_right hm,List.not_mem_nil] at hv
  mates := by
    intro u v hv hv'
    cases u with
    | source _ _ => simp [Graph.queries] at hv
    | target i t =>
      by_cases hm : f.mate i t = true
      · by_cases hh : f.cut ≤ f.rank (.source (!i) t)
        · simp [dag,graph,Graph.queries,hm,hh] at hv
        · simp [dag,graph,Graph.queries,hm,hh] at hv
          subst v
          exact List.mem_filter.mpr ⟨mates i t hm hv',decide_eq_true (Nat.lt_of_not_ge hh)⟩
      · simp [dag,graph,Graph.queries,hm] at hv
  initials := by
    intro seed hs
    obtain ⟨v,hv,hc⟩ := starts _ hs
    rw [hv,part]
    split
    next h => exact fun he => List.mem_filter.mpr ⟨hc he,decide_eq_true h⟩
    next h => exact fun he => List.mem_filter.mpr ⟨hc he,decide_eq_true (Nat.lt_of_not_ge h)⟩

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority

open WMI.Search WMI.Search.Cut

variable {E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r} {p : Priority E r}
variable {Δ : ℕ} {labels : List E}

def pool (p : Priority E r) (s : c.At) (labels : List E) : Bool → Seen
  | false => (List.finRange r).map (fun i => .source false (p.tag (s.b₀ i)))
  | true => labels.map (fun e => .source true (p.tag (.inl e)))

theorem covers_left (p : Priority E r) (s : c.At) (labels : List E) (side : Bool) (i : Fin r) :
    Covers side (p.pool s labels side) (.source false (p.tag (s.b₀ i))) := by
  intro h
  cases side
  · exact List.mem_map.mpr ⟨i,by simp,rfl⟩
  · simp [fee] at h

theorem covers_right (p : Priority E r) (s : c.At) (hl : ∀ e, e ∈ labels)
    (side : Bool) (e : E) :
    Covers side (p.pool s labels side) (.source true (p.tag (.inl e))) := by
  intro h
  cases side
  · simp [fee] at h
  · exact List.mem_map.mpr ⟨e,hl e,rfl⟩

variable [DecidableEq E] [DecidableEq K]
variable (hp : Prices c s x y Δ) (ht : p.Valid s x y) (hl : ∀ e, e ∈ labels)
    (mask : Bool → ℕ → Bool) (cut : ℕ)

theorem covers_mates (side : Bool) (i : Bool) (t : ℕ)
    (hm : (freeze hp ht hl mask cut).mate i t = true) :
    Covers side (p.pool s labels side) (.source (!i) t) := by
  obtain ⟨a,ha,_,hu,hv⟩ := (adj_iff hp ht hl mask cut).mp hm
  rw [← hv]
  cases ha with
  | back e he =>
    simp only [back,node,ite_eq_left he]
    obtain ⟨j,hj⟩ := he
    rw [← hj]
    exact p.covers_left s labels side j
  | forward e he =>
    simp only [forward,node,ite_eq_right he]
    exact p.covers_right s hl side e
  | left e j _ _ => simp only [left,p.basic_left] at hu; cases hu
  | right e j he _ => simp [right,node,he] at hu

omit [DecidableEq E] [DecidableEq K] in
theorem covers_seeds (p : Priority E r) (s : c.At) (labels : List E) (f : Frozen)
    (side : Bool) (seed : Seed) (hs : seed ∈ p.seeds s f) :
    ∃ v, seed.2 = f.part v ∧ Covers side (p.pool s labels side) v := by
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp hs
  cases hj : s.b₀ i with
  | inl => simp [hj] at he
  | inr j =>
    simp [hj] at he
    refine ⟨.source false (p.tag (.inr j)),by rw [← he],?_⟩
    rw [← hj]
    exact p.covers_left s labels side i

def actual_supply (side : Bool) :
    let f := freeze hp ht hl mask cut
    Supply f.dag (p.seeds s f) side :=
  let f := freeze hp ht hl mask cut
  f.supply side (p.pool s labels side) (p.seeds s f)
    (covers_mates hp ht hl mask cut side) (p.covers_seeds s labels f side)

theorem inventory_bounds (side : Bool) :
    let f := freeze hp ht hl mask cut
    quantity side (reference f.dag (p.seeds s f) [] []) ≤ if side then labels.length else r := by
  let f := freeze hp ht hl mask cut
  have h := source_inventory (actual_supply hp ht hl mask cut side) [] []
  refine h.trans ?_
  change Search.left (f.upper (p.pool s labels side)) [] +
    Search.left (f.lower (p.pool s labels side)) [] ≤ _
  have hx (u : Seen) : Search.left u [] = u.length := by simp [Search.left]
  rw [hx,hx,f.inventory]
  cases side <;> simp [pool]

theorem visible_success {k : Fin r} (hr : 0 < r)
    (h : Visible p s x y mask (true,.inr k)) :
    let f := freeze hp ht hl mask cut
    ∃ cap events, doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events) ∧
      ∃ e ∈ events, cost e = .win :=
  (visible_path hp ht hl mask cut h).doubling_win (terminal hp ht hl mask cut k) hr
    (inventory_bounds hp ht hl mask cut false) (inventory_bounds hp ht hl mask cut true)

theorem fresh_success {k : Fin r} (hr : 0 < r) (h : TightPath s x y (true,.inr k)) :
    let f := freeze hp ht hl (fun _ _ => false) cut
    ∃ cap events, doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events) ∧
      ∃ e ∈ events, cost e = .win :=
  visible_success hp ht hl _ cut hr (fresh p h)

end WMI.GX.Net.Priority


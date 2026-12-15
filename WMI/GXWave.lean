import WMI.GXDialCost

/-!
# Parallel threshold Dijkstra

A *wave* takes only vertices ready at its start. It settles all of
them and relaxes their rows simultaneously (their labels cannot
change during the wave). The proof also handles zero-length arcs
inside a wave. Only an empty wave advances the threshold.
-/
namespace WMI.GX.Dist.Wave
open WMI.GX.Dist.Dial

variable {V : Type} [DecidableEq V]
variable {es fs : List (Edge V)} {d a : V → ℕ} {k H : ℕ} {v : V}

theorem clamp (hl : ∀ v, d v ≤ H) (fs : List (Edge V)) :
    sweep (fs.map fun e => {e with len := min H e.len}) d = sweep fs d := by
  induction fs generalizing d with
  | nil => rfl
  | cons e fs ih =>
    have he : relax d {e with len := min H e.len} = relax d e := by
      simp only [relax]
      have := hl e.dst
      have h : min (d e.dst) (d e.src + min H e.len) = min (d e.dst) (d e.src + e.len) := by omega
      rw [h]
    rw [List.map_cons]
    change sweep _ (relax d {e with len := min H e.len}) = sweep fs (relax d e)
    rw [he]
    exact ih (fun v => (relax_le _ _ v).trans (hl v))

theorem floor (hf : ∀ e ∈ fs, k ≤ d e.src) (v : V) :
    min (d v) k ≤ sweep fs d v := by
  induction fs generalizing d with
  | nil => exact min_le_left _ _
  | cons e fs ih =>
    have hh (u : V) : min (d u) k ≤ relax d e u := by
      have := hf e (by simp)
      by_cases hu : u = e.dst
      · rw [hu,relax,Function.update_self]
        omega
      · rw [relax,Function.update_of_ne hu]
        exact min_le_left _ _
    refine le_trans (le_min (hh v) (min_le_right _ _)) (ih ?_)
    intro f hm
    exact (le_min (hf _ (by simp [hm])) le_rfl).trans (hh f.src)

theorem moved (h : sweep fs d v ≠ d v) : ∃ e ∈ fs, e.dst = v := by
  induction fs generalizing d with
  | nil => exact (h rfl).elim
  | cons e fs ih =>
    by_cases hv : v = e.dst
    · exact ⟨e,by simp,hv.symm⟩
    · have he : relax d e v = d v := by rw [relax,Function.update_of_ne hv]
      obtain ⟨f,hf,hq⟩ := ih (d:=relax d e) (fun e => h (e.trans he))
      exact ⟨f,by simp [hf],hq⟩

structure Mark (V : Type) where
  time : ℕ
  label : V → ℕ
  closed : Finset V

variable {s : Mark V} {vs : List V} {adj : Adjacency V}

def Ready (s : Mark V) (v : V) : Prop := v ∉ s.closed ∧ s.label v = s.time

instance (s : Mark V) (v : V) : Decidable (Ready s v) := by unfold Ready;infer_instance

def front (vs : List V) (s : Mark V) := vs.filter (Ready s)

theorem mem_front (cover : ∀ v, v ∈ vs) : v ∈ front vs s ↔ Ready s v := by
  simp [front,cover]

structure Good (H : ℕ) (a : V → ℕ) (es : List (Edge V)) (s : Mark V) : Prop where
  sound : Sound a es s.label
  start : ∀ v, s.label v ≤ a v
  cap : ∀ v, s.label v ≤ H
  lower : ∀ v, v ∉ s.closed → s.time ≤ s.label v
  upper : ∀ v ∈ s.closed, s.label v ≤ s.time
  bell : ∀ e ∈ es, e.src ∈ s.closed → s.label e.dst ≤ s.label e.src + e.len

omit [DecidableEq V] in
theorem seed (ha : ∀ v, a v ≤ H) : Good H a es ⟨0,a,∅⟩ :=
  ⟨fun v => .init v,fun _ => le_rfl,ha,fun _ _ => Nat.zero_le _,by simp,by simp⟩

theorem Good.close (h : Good H a es s) (ht : H ≤ s.time) : Minimum a es s.label := by
  refine ⟨h.sound,?_⟩
  intro v i hp
  induction hp with
  | init v => exact h.start v
  | @step v i e he hs _ ih =>
    subst v
    by_cases hv : e.src ∈ s.closed
    · exact (h.bell e he hv).trans (Nat.add_le_add_right ih _)
    · exact (h.cap _).trans (ht.trans ((h.lower _ hv).trans (ih.trans (Nat.le_add_right _ _))))

theorem Good.advance (h : Good H a es s) (cover : ∀ v, v ∈ vs) (empty : front vs s = []) :
    Good H a es {s with time := s.time+1} := by
  refine ⟨h.sound,h.start,h.cap,?_,fun v hv => Nat.le_succ_of_le (h.upper _ hv),h.bell⟩
  intro v hv
  have hl := h.lower v hv
  by_contra! hl'
  have hm : v ∈ front vs s := (mem_front cover).mpr ⟨hv,by dsimp at hl'; omega⟩
  simp [empty] at hm

def batch (H : ℕ) (vs : List V) (adj : Adjacency V) (s : Mark V) : Mark V :=
  let ready := front vs s
  let work := ready.flatMap adj
  ⟨s.time, sweep (work.map fun e => {e with len := min H e.len}) s.label,
    s.closed ∪ ready.toFinset⟩

theorem member (cover : ∀ v, v ∈ vs) (hrow : ∀ u, Row es u (adj u)) (e : Edge V) :
    e ∈ (front vs s).flatMap adj ↔ e ∈ es ∧ Ready s e.src := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨hm,rfl⟩ := (hrow _ _).mp he
    exact ⟨hm,(mem_front cover).mp hu⟩
  · rintro ⟨hm,hr⟩
    exact ⟨_,(mem_front cover).mpr hr,(hrow _ _).mpr ⟨hm,rfl⟩⟩

theorem Good.batch (h : Good H a es s) (cover : ∀ v, v ∈ vs) (hrow : ∀ u, Row es u (adj u)) :
    Good H a es (Wave.batch H vs adj s) := by
  let fs := (front vs s).flatMap adj
  have hf : ∀ e ∈ fs, s.time ≤ s.label e.src :=
    fun e he => ((member cover hrow e).mp he).2.2.ge
  have stay (v : V) (hv : s.label v ≤ s.time) : sweep fs s.label v = s.label v :=
    le_antisymm (sweep_le _ _ _) ((min_eq_left hv) ▸ floor hf v)
  unfold Wave.batch
  dsimp only
  rw [clamp h.cap]
  refine ⟨h.sound.sweep (fun e he => ((member cover hrow e).mp he).1),
    fun v => (sweep_le _ _ _).trans (h.start v),fun v => (sweep_le _ _ _).trans (h.cap v),?_,?_,?_⟩
  · intro v hv
    dsimp only at hv ⊢
    have hl := h.lower v (fun hz => hv (Finset.mem_union_left _ hz))
    exact (le_min hl le_rfl).trans (floor hf v)
  · intro v hv
    rcases Finset.mem_union.mp hv with hz|hz
    · exact (sweep_le _ _ _).trans (h.upper _ hz)
    · exact (sweep_le _ _ _).trans ((mem_front cover).mp (List.mem_toFinset.mp hz)).2.le
  · intro e he hv
    dsimp only
    rcases Finset.mem_union.mp hv with hz|hz
    · rw [stay _ (h.upper _ hz)]
      exact (sweep_le _ _ _).trans (h.bell _ he hz)
    · have hr := (mem_front cover).mp (List.mem_toFinset.mp hz)
      rw [stay _ hr.2.le]
      exact sweep_edge _ _ ((member cover hrow e).mpr ⟨he,hr⟩)

theorem Good.wake (h : Good H a es s) (cover : ∀ v, v ∈ vs) (hrow : ∀ u, Row es u (adj u))
    (hr : Ready (Wave.batch H vs adj s) v) :
    ∃ e ∈ es, Ready s e.src ∧ e.dst = v := by
  obtain ⟨hv,he⟩ := hr
  simp only [Wave.batch,Finset.mem_union,List.mem_toFinset,mem_front cover,not_or] at hv
  simp only [Wave.batch,clamp h.cap] at he
  have hn : sweep ((front vs s).flatMap adj) s.label v ≠ s.label v := by
    intro hx
    exact hv.2 ⟨hv.1,hx.symm.trans he⟩
  obtain ⟨e,hm,hd⟩ := moved hn
  obtain ⟨hz,hr⟩ := (member cover hrow _).mp hm
  exact ⟨e,hz,hr,hd⟩

end WMI.GX.Dist.Wave

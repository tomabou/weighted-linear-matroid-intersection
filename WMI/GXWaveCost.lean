import WMI.GXWave

/-!
# Wave count without a factor for the number of vertices

Outside a small feedback set B, every arc strictly increases a
four-valued rank. Repeated waves at the same threshold either close
a new member of B or increase the lower bound on all ready ranks.
This yields at most five scans per threshold and four per member of B.
-/
namespace WMI.GX.Dist.Wave
open WMI.GX.Dist.Dial

variable {V : Type} [DecidableEq V]
variable {es : List (Edge V)} {a : V → ℕ} {H : ℕ}
variable {s : Mark V} {vs : List V} {adj : Adjacency V}

def flow (H : ℕ) (vs : List V) (adj : Adjacency V) : ℕ → Mark V → List (List V) × Mark V
  | 0,st => ([],st)
  | fuel+1,st =>
    if st.time < H then
      let fs := front vs st
      let st' := if fs = [] then { st with time := st.time+1 } else batch H vs adj st
      let tail := flow H vs adj fuel st'
      (fs :: tail.1,tail.2)
    else ([],st)

theorem single (H : ℕ) (vs : List V) (adj : Adjacency V) (fuel : ℕ) (st : Mark V)
    (nd : vs.Nodup) :
    let ts := (flow H vs adj fuel st).1
    ts.length ≤ fuel ∧ ts.flatten.Nodup ∧ ∀ v ∈ ts.flatten, v ∉ st.closed := by
  induction fuel generalizing st with
  | zero => simp [flow]
  | succ fuel ih =>
    rw [flow]
    split
    · let fs := front vs st
      let st' := if fs = [] then { st with time := st.time+1 } else batch H vs adj st
      have inc : ∀ v ∈ st.closed, v ∈ st'.closed := by
        intro v hv
        dsimp only [st']
        split
        · exact hv
        · exact Finset.mem_union_left _ hv
      have closed : ∀ v ∈ fs, v ∈ st'.closed := by
        intro v hv
        dsimp only [st']
        split
        next he => simp [he] at hv
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hv)
      have fresh : ∀ v ∈ fs, v ∉ st.closed := by
        intro v hv
        exact (of_decide_eq_true (List.mem_filter.mp hv).2).1
      obtain ⟨hlen,hn,hs⟩ := ih st'
      change (fs :: (flow H vs adj fuel st').1).length ≤ fuel+1 ∧ _
      rw [List.length_cons,List.flatten_cons,List.nodup_append]
      refine ⟨Nat.succ_le_succ hlen,⟨nd.filter _,hn,?_⟩,?_⟩
      · intro v hv u hu eq
        subst u
        exact hs v hu (closed v hv)
      · intro v hv
        rcases List.mem_append.mp hv with h|h
        · exact fresh v h
        · exact fun hz => hs v h (inc v hz)
    · simp

variable {B : Finset V} {kind : V → ℕ} {lo : ℕ}

def pot (H : ℕ) (B : Finset V) (s : Mark V) :=
  5*(H-s.time) + 4*(B \ s.closed).card

structure Level (kind : V → ℕ) (s : Mark V) (lo : ℕ) : Prop where
  cap : lo ≤ 4
  lower : ∀ v, Ready s v → lo ≤ kind v

omit [DecidableEq V] in
theorem ground (kind : V → ℕ) (st : Mark V) : Level kind st 0 :=
  ⟨by decide,fun _ _ => Nat.zero_le _⟩

theorem drop_member {t : Mark V} (hs : s.closed ⊆ t.closed)
    (h : ∃ v ∈ B, v ∈ t.closed ∧ v ∉ s.closed) :
    (B \ t.closed).card < (B \ s.closed).card := by
  obtain ⟨v,hv,ht,hv'⟩ := h
  apply Finset.card_lt_card
  refine ⟨fun u hu => ?_,fun sub => ?_⟩
  · obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨hb,fun h => hn (hs h)⟩
  · exact (Finset.mem_sdiff.mp (sub (Finset.mem_sdiff.mpr ⟨hv,hv'⟩))).2 ht

theorem level_step (h : Good H a es s) (cover : ∀ v, v ∈ vs)
    (hrow : ∀ u, Row es u (adj u)) (ne : front vs s ≠ [])
    (hkind : ∀ v, kind v < 4)
    (advance : ∀ e ∈ es, e.src ∉ B → kind e.src < kind e.dst)
    (lvl : Level kind s lo) :
    let t := batch H vs adj s
    ∃ next, Level kind t next ∧ pot H B t + lo + 1 ≤ pot H B s + next := by
  intro t
  have bound : lo < 4 := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
    exact (lvl.lower _ ((mem_front cover).mp hv)).trans_lt (hkind v)
  have inc : s.closed ⊆ t.closed := fun _ hv => Finset.mem_union_left _ hv
  have he : t.time = s.time := rfl
  by_cases hit : ∃ v ∈ B, Ready s v
  · obtain ⟨v,hv,hr⟩ := hit
    have hv' : v ∈ t.closed :=
      Finset.mem_union_right _ (List.mem_toFinset.mpr ((mem_front cover).mpr hr))
    have hd : (B \ t.closed).card < (B \ s.closed).card :=
      drop_member inc ⟨v,hv,hv',hr.1⟩
    refine ⟨0,ground _ _,?_⟩
    unfold pot
    omega
  · have mono : (B \ t.closed).card ≤ (B \ s.closed).card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨hb,fun h => hn (inc h)⟩
    refine ⟨lo+1,⟨bound,?_⟩,by unfold pot;omega⟩
    intro v hv
    obtain ⟨e,he,hr,rfl⟩ := h.wake cover hrow hv
    exact (lvl.lower _ hr).trans_lt (advance _ he (fun hz => hit ⟨e.src,hz,hr⟩))

theorem enough {fuel : ℕ} (h : Good H a es s) (cover : ∀ v, v ∈ vs)
    (hrow : ∀ u, Row es u (adj u))
    (hkind : ∀ v, kind v < 4)
    (advance : ∀ e ∈ es, e.src ∉ B → kind e.src < kind e.dst)
    (lvl : Level kind s lo) (hf : pot H B s ≤ fuel + lo) :
    Minimum a es (flow H vs adj fuel s).2.label := by
  induction fuel generalizing lo s with
  | zero =>
    have he : H ≤ s.time := by have := lvl.cap; unfold pot at hf; omega
    exact h.close he
  | succ fuel ih =>
    rw [flow]
    split
    next ht =>
      dsimp only
      split
      next empty =>
        refine ih (h.advance cover empty) (ground _ _) ?_
        have := lvl.cap
        unfold pot at *
        dsimp only
        omega
      next ne =>
        obtain ⟨next,lv,hb⟩ := level_step h cover hrow ne hkind advance lvl
        exact ih (h.batch cover hrow) lv (by omega)
    next ht => exact h.close (le_of_not_gt ht)

def search (H : ℕ) (a : V → ℕ) (vs : List V) (adj : Adjacency V) (r : ℕ) :=
  flow H vs adj (5*H + 4*r) ⟨0,a,∅⟩

theorem exact [Fintype V] (ha : ∀ v, a v ≤ H) (cover : ∀ v, v ∈ vs) (nd : vs.Nodup)
    (hrow : ∀ u, Row es u (adj u)) (hkind : ∀ v, kind v < 4)
    (advance : ∀ e ∈ es, e.src ∉ B → kind e.src < kind e.dst)
    {r : ℕ} (small : B.card ≤ r) :
    let result := search H a vs adj r
    result.2.label = run es a (Fintype.card V) ∧
    result.1.length ≤ 5*H + 4*r ∧ result.1.flatten.Nodup := by
  intro result
  have hm : Minimum a es result.2.label := enough (seed ha) cover hrow hkind advance (ground _ _) (by
    simp [pot];omega)
  have hu := Dist.enough a es _ (le_refl (Fintype.card V))
  obtain ⟨len,nd',_⟩ := single H vs adj (5*H+4*r) ⟨0,a,∅⟩ nd
  refine ⟨?_,len,nd'⟩
  funext v
  exact le_antisymm (hm.2 _ _ (hu.1 _)) (hu.2 _ _ (hm.1 _))

end WMI.GX.Dist.Wave

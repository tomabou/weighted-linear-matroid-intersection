import WMI.GXDial

/-!
# Saturated Dijkstra: potential and exact label vector

Each nonempty dispatch removes one request. Scanning a row removes
two credits for each arc: one for processing it, one for a possible
new request. Empty dispatches consume a threshold. Queue operations,
adjacency-table operations and edge inspections are counted here as
events, not as compiled instructions.
-/

namespace WMI.GX.Dist.Dial
open Finset

variable {V : Type}
variable {a : V → ℕ} {es fs : List (Edge V)} {H k : ℕ} {q : Queue V} {v : V}
variable {s : State V} {xs : List V} {u : V} {adj : Adjacency V}

def load (H : ℕ) (q : Queue V) : ℕ := ∑ i ∈ range H, (q i).length

theorem push_load (H : ℕ) (q : Queue V) (k : ℕ) (v : V) :
    load H (push H q k v) ≤ load H q + 1 := by
  unfold push
  split
  next hk =>
    have h (i : ℕ) :
        ((Function.update q k (v::q k)) i).length = (q i).length + (if k=i then 1 else 0) := by
      by_cases hi : i=k
      · simp [hi]
      · simp [hi,Ne.symm hi]
    simp only [load,h,sum_add_distrib]
    simp [hk]
  · omega

theorem offer_load (H : ℕ) (q : Queue V) (k : ℕ) (fs : List (Edge V)) :
    load H (offer H q k fs) ≤ load H q + fs.length := by
  induction fs generalizing q with
  | nil => exact le_rfl
  | cons e fs ih =>
    let p := push H q (k + min H e.len) e.dst
    have hp : load H p ≤ load H q + 1 := push_load _ _ _ _
    change load H (offer H p k fs) ≤ load H q + (fs.length+1)
    have := ih p
    omega

theorem start_load (H : ℕ) (a : V → ℕ) (vs : List V) :
    load H (start H a vs) ≤ vs.length := by
  induction vs using List.reverseRecOn with
  | nil => simp [start,load]
  | append_singleton xs u ih =>
    rw [List.length_append,List.length_singleton]
    unfold start
    rw [List.foldl_append]
    exact (push_load H (start H a xs) (a u) u).trans (Nat.add_le_add_right ih _)

theorem pop_load (hp : s.queue s.time = u::xs) (ht : s.time < H) :
    load H (pop s xs).queue + 1 = load H s.queue := by
  have h (i : ℕ) : (s.queue i).length =
      ((pop s xs).queue i).length + (if s.time=i then 1 else 0) := by
    by_cases hi : i=s.time
    · simp [hi,pop,hp]
    · simp [pop,hi,Ne.symm hi]
  simp only [load,h,sum_add_distrib]
  simp [ht]

variable [Fintype V]

def backlog (H : ℕ) (adj : Adjacency V) (s : State V) : ℕ :=
  ∑ v, if s.label v < H then 0 else (adj v).length

def remaining (H : ℕ) (adj : Adjacency V) (s : State V) :=
  H-s.time + load H s.queue + 2*backlog H adj s

variable [DecidableEq V]

theorem settle_cost (adj : Adjacency V) (xs : List V) (ht : s.time < H) (hu : ¬ s.label u < H) :
    backlog H adj (settle s H u xs (adj u)) + (adj u).length = backlog H adj s := by
  let t := settle s H u xs (adj u)
  have h (v : V) : (if s.label v < H then 0 else (adj v).length) =
      (if t.label v < H then 0 else (adj v).length) + (if u=v then (adj u).length else 0) := by
    by_cases hv : v = u
    · simp [hv,t,settle,ht,hu]
    · simp [t,settle,hv,Ne.symm hv]
  unfold backlog
  conv_rhs => simp only [h,sum_add_distrib]
  simp [t]

theorem tick_cost (adj : Adjacency V) (ht : s.time < H) :
    0 < (tick H adj s).1 ∧
      (tick H adj s).1 + remaining H adj (tick H adj s).2 ≤ remaining H adj s := by
  unfold tick
  cases hp : s.queue s.time with
  | nil =>
    change 0 < 1 ∧ 1 + (H-(s.time+1) + load H s.queue + 2*backlog H adj s) ≤ _
    unfold remaining
    omega
  | cons u xs =>
    dsimp only
    have hl := pop_load hp ht
    split
    · change 0 < 1 ∧ 1 + (H-s.time + load H (pop s xs).queue + 2*backlog H adj s) ≤ _
      unfold remaining
      omega
    next hu =>
      have hi := settle_cost adj xs ht hu
      have hq : load H (settle s H u xs (adj u)).queue ≤ load H (pop s xs).queue + (adj u).length :=
        offer_load H (pop s xs).queue s.time (adj u)
      unfold remaining
      dsimp only
      have : (settle s H u xs (adj u)).time = s.time := rfl
      omega

theorem Valid.loop {fuel : ℕ} (h : Valid H a es s) (hrow : ∀ v, Row es v (adj v))
    (ha : ∀ v, a v ≤ H) (hf : remaining H adj s ≤ fuel) :
    let endState := Dial.loop H adj fuel s
    Minimum a es endState.2.label ∧ endState.1 ≤ remaining H adj s := by
  induction fuel generalizing s with
  | zero =>
    have : H ≤ s.time := by unfold remaining at hf;omega
    exact ⟨h.close this ha,Nat.zero_le _⟩
  | succ fuel ih =>
    rw [Dial.loop]
    split
    next ht =>
      obtain ⟨hp,hcost⟩ := tick_cost adj ht
      have hnext := ih (h.tick ht hrow) (by omega)
      dsimp only at hnext ⊢
      exact ⟨hnext.1,by omega⟩
    next ht => exact ⟨h.close (le_of_not_gt ht) ha,Nat.zero_le _⟩

def group (es : List (Edge V)) : Adjacency V :=
  es.foldl (fun adj e => Function.update adj e.src (e::adj e.src)) (fun _ => [])

omit [Fintype V] in
theorem group_row (es : List (Edge V)) (v : V) : Row es v (group es v) := by
  intro e
  induction es using List.reverseRecOn with
  | nil => simp [group]
  | append_singleton es f ih =>
    have h : group (es ++ [f]) = Function.update (group es) f.src (f::group es f.src) := by
      simp [group]
    rw [h,List.mem_append,List.mem_singleton]
    by_cases hv : v = f.src
    · rw [hv,Function.update_self,List.mem_cons]
      rw [hv] at ih
      rw [ih]
      constructor
      · rintro (rfl|⟨he,hs⟩)
        · exact ⟨.inr rfl,rfl⟩
        · exact ⟨.inl he,hs⟩
      · rintro ⟨he,hs⟩
        rcases he with he|rfl
        · exact .inr ⟨he,hs⟩
        · exact .inl rfl
    · rw [Function.update_of_ne hv,ih]
      exact ⟨fun z => ⟨.inl z.1,z.2⟩,fun z => ⟨z.1.resolve_right (by
        rintro rfl; exact hv z.2.symm),z.2⟩⟩

theorem group_size (es : List (Edge V)) : (∑ v, (group es v).length) = es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [group]
  | append_singleton es f ih =>
    have h : group (es ++ [f]) = Function.update (group es) f.src (f::group es f.src) := by
      simp [group]
    have hinc (v : V) : (group (es ++ [f]) v).length =
        (group es v).length + (if f.src=v then 1 else 0) := by
      rw [h]
      by_cases hv : v = f.src
      · simp [hv]
      · simp [hv,Ne.symm hv]
    simp only [hinc,sum_add_distrib,ih]
    simp

def solve (H : ℕ) (a : V → ℕ) (vs : List V) (es : List (Edge V)) : ℕ × State V :=
  loop H (group es) (H + vs.length + 2*es.length) ⟨0,fun _ => H,start H a vs⟩

theorem exact {vs : List V} (cover : ∀ v, v ∈ vs) (ha : ∀ v, a v ≤ H) (es : List (Edge V)) :
    let result := solve H a vs es
    result.2.label = run es a (Fintype.card V) ∧
      result.1 ≤ H + vs.length + 2*es.length := by
  let s : State V := ⟨0,fun _ => H,start H a vs⟩
  have hf : remaining H (group es) s ≤ H + vs.length + 2*es.length := by
    simpa only [remaining,s,backlog,Nat.sub_zero,lt_self_iff_false,ite_false,group_size,Nat.add_assoc]
      using Nat.add_le_add_left (Nat.add_le_add_right (start_load H a vs) (2*es.length)) H
  obtain ⟨hm,ht⟩ := (initialized (a:=a) cover).loop (group_row es) ha hf
  have h := enough a es _ (le_refl (Fintype.card V))
  refine ⟨?_,ht.trans hf⟩
  funext v
  exact le_antisymm (hm.2 _ _ (h.1 v)) (h.2 _ _ (hm.1 v))

end WMI.GX.Dist.Dial

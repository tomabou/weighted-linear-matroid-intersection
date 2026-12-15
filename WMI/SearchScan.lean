import WMI.SearchPlay
import WMI.SearchLayout
import WMI.SearchScheduled

/-!
# Exact table scans for every chronological DFS query

Both failure and success of a live slot query are computed by the
original frozen table's first-unspent scan, with the spent mask updated
by the actual preceding exposure events. The accepted doubling trial
(including when it exhausts all roots) admits this playback. No ordering
or replay premise is required of the search transcript.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {F E K : Type} [Field K] {r : ℕ} {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {s : c.At} {x y : Labels E r}
variable {p : Priority E r} {Δ : ℕ} {labels : List E}
variable {z : Layout (E ⊕ Fin r) F K r}

def spent (f : Frozen) (m : Frozen.Marks) (i : Bool) (tag : F → ℕ) (j : F) :=
  f.spent i (tag j) || decide (f.Was m (.target i (tag j)))

theorem spent_start (f : Frozen) (i : Bool) (tag : F → ℕ) :
    spent f ([],[]) i tag = fun j => f.spent i (tag j) := by
  funext j
  simp [spent,Frozen.Was]

theorem spent_mark (f : Frozen) (m : Frozen.Marks) (v : Node) (i : Bool)
    (tag : F → ℕ) (j : F) :
    spent f (f.mark m v) i tag j = (decide (Node.target i (tag j) = v) || spent f m i tag j) := by
  simp [spent,f.was_mark,Bool.or_left_comm]

theorem spent_update [DecidableEq F] (f : Frozen) (m : Frozen.Marks) (i : Bool)
    (tag : F → ℕ) (inj : Function.Injective tag) (j : F) :
    spent f (f.mark m (.target i (tag j))) i tag =
      Function.update (spent f m i tag) j true := by
  funext k
  by_cases h : k = j
  · subst k; simp [spent_mark]
  · simp [spent_mark,inj.eq_iff,h,Function.update_of_ne]

theorem spent_untouched (f : Frozen) (m : Frozen.Marks) (v : Node) (i : Bool)
    (tag : F → ℕ) (h : ∀ t, Node.target i t ≠ v) :
    spent f (f.mark m v) i tag = spent f m i tag := by
  funext j; simp [spent_mark,h]

variable [DecidableEq E] [DecidableEq K] (hp : Prices c s x y Δ) (ht : p.Valid s x y)
    (hl : ∀ e, e ∈ labels) (mask : Bool → ℕ → Bool) (cut : ℕ)
variable {slots : List F} {d : Table (Fin r) F K} {q : Table F (Fin r) K}

theorem left_scan (hz : z.basic = s.b₀) (ha : z.A = s.A₀)
    (hd : d.a = z.grid)
    (hb : ∀ i, (d.src i).p = x (z.basic i))
    (hf : ∀ j e, z.free j = .inl e → (d.tgt j).p = x (.inl e))
    (cover : ∀ j, j ∈ slots) (i : Fin r) (m : Frozen.Marks) :
    let f := freeze hp ht hl mask cut
    let tag := fun j => p.tag (z.free j)
    (d.scan (leftSlots hp ht hl mask cut z slots) (spent f m false tag) i).map tag =
      f.rowScan m false (p.tag (z.basic i)) := by
  intro f tag
  rw [hz,Frozen.rowScan]
  have eq := left_exact hp ht hl mask cut hz cover i
  dsimp only at eq
  rw [← eq,List.find?_map,Table.scan]
  apply congrArg (Option.map tag)
  apply List.find?_congr
  intro j hj
  have hmem := List.mem_map_of_mem (f:=tag) hj
  unfold tag at hmem
  rw [eq] at hmem
  obtain ⟨hmask,_,a,_,he,_⟩ := (row_left hp ht hl mask cut _ _).mp hmem
  have htight := ((left_slot_iff hp ht hl mask cut hz ha hd hb hf cover i j
    (p.inj he).symm).mp hj).2
  apply Bool.eq_iff_iff.mpr
  rw [Table.candidate_iff]
  simp [spent,tag,f,freeze,hmask,htight]

theorem right_scan (hz : z.basic = s.b₁) (ha : z.A = s.A₁)
    (hd : q.a = z.grid.transpose)
    (hb : ∀ i, (q.tgt i).p = -y (z.basic i))
    (hf : ∀ j e, z.free j = .inl e → (q.src j).p = -y (.inl e))
    (j : F) {e : E} (he : z.free j = .inl e) (m : Frozen.Marks) :
    let f := freeze hp ht hl mask cut
    let tag := fun i => p.tag (z.basic i)
    (q.scan (rightCandidates hp ht hl mask cut z q) (spent f m true tag) j).map tag =
      f.rowScan m true (p.tag (z.free j)) := by
  intro f tag
  have eq := right_exact hp ht hl mask cut hz j
  dsimp only at eq
  rw [Frozen.rowScan,← eq,List.find?_map,Table.scan]
  have hrow : rightCandidates hp ht hl mask cut z q j = rightSlots hp ht hl mask cut z j :=
    by simp [rightCandidates,he]
  rw [hrow]
  apply congrArg (Option.map tag)
  apply List.find?_congr
  intro i hi
  obtain ⟨hmask,htight⟩ := (right_slot_iff hp ht hl mask cut hz ha hd hb hf j i he).mp hi
  apply Bool.eq_iff_iff.mpr
  rw [Table.candidate_iff]
  simp [spent,tag,f,freeze,hmask,htight]

theorem doubling_play {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : let f := freeze hp ht hl mask cut
              doubling r labels.length f.dag (p.seeds s f) [] [] = some (cap,events)) :
    let f := freeze hp ht hl mask cut
    ∃ stack n, f.Plays [] ([],[]) events stack n ∧
      ((∃ e ∈ events, cost e = .win) → Stack.read [] events = .won stack) ∧
      ((¬∃ e ∈ events, cost e = .win) → stack = []) := by
  intro f
  have shape (a : Seed) (ha : a ∈ p.seeds s f) : ∃ v, a.2 = f.part v := by
    obtain ⟨v,hv,_⟩ := p.covers_seeds s labels f false a ha
    exact ⟨v,hv⟩
  have hu : f.Unsplit := split_order hp ht hl mask cut
  obtain ⟨stack,n,hplay⟩ := Frozen.answer_play hu shape (p.leftRoots s f) [] []
  obtain ⟨_,he,_⟩ := certified_doubling hr f.dag (p.seeds s f) [] []
    (inventory_bounds hp ht hl mask cut false) (inventory_bounds hp ht hl mask cut true)
  have hres : some (cap,events) = _ := result.symm.trans he
  have eq := (Prod.mk.inj (Option.some.inj hres)).2
  subst events
  exact ⟨stack,n,hplay,hplay.win_stack,hplay.final_no_hit⟩

theorem scheduled_play {cap : ℕ} {events : List Event} (hr : 0 < r)
    (result : scheduled hp ht hl mask cut = some (cap,events)) :
    let f := freeze hp ht hl mask cut
    ∃ stack n, f.Plays [] ([],[]) events stack n ∧
      ((∃ e ∈ events, cost e = .win) →
        ∃ ps, Stack.exchanges events = some ps ∧ stack = Stack.back ps.reverse ∧
          Stack.Alternating ps.reverse false ∧ ps ≠ [] ∧ ps.length % 2 = 0) ∧
      ((¬∃ e ∈ events, cost e = .win) → stack = []) := by
  rw [scheduled_exact] at result
  obtain ⟨st,n,play,win,fail⟩ := doubling_play hp ht hl mask cut hr result
  refine ⟨st,n,play,?_,fail⟩
  intro hit
  obtain ⟨st',he,hw⟩ := Stack.doubling_stack hr
    (inventory_bounds hp ht hl mask cut false) (inventory_bounds hp ht hl mask cut true) result hit
  obtain rfl := Stack.Result.won.inj ((win hit).symm.trans he)
  obtain ⟨ps,rfl,ne,alt⟩ := hw.triples (p.leftRoots s _)
  refine ⟨ps.reverse,?_,by simp,by simpa using alt,by simpa using ne,by simpa using alt.parity⟩
  simp [Stack.exchanges,he,Stack.parse_back]

end WMI.GX.Net.Priority

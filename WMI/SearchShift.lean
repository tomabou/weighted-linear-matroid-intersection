import WMI.SearchDebit

/-!
# Constant-offset replay of the actual (reduced) transcript

The omitted roots affect only the virtual clock. Each was a singleton
with three inert events. The shift uses the current deficit minus the
active seed count. Computing it needs no scan of the skipped slots.
-/
namespace WMI.Search.Cut.Frozen
variable {f : Frozen} {s t : Seen} {m n : Marks} {es : List Event}
variable {i : Bool} {g : ℕ}

theorem Plays.target (h : f.Plays s m es t n) :
    f.Was n (.target i g) ↔ f.Was m (.target i g) ∨ Event.expose i g ∈ es := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    rw [ih]
    cases step <;> simp [was_mark,or_left_comm,or_assoc]

theorem dark_noexpose (ss : List Seed) : Event.expose i g ∉ ss.flatMap darkTriple := by
  intro h
  obtain ⟨_,_,he⟩ := List.mem_flatMap.mp h
  unfold darkTriple at he
  split at he <;> simp at he

end WMI.Search.Cut.Frozen

namespace WMI.GX.Net.Priority.Sheet
open WMI.Search WMI.Search.Cut
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {s : c.At}
variable {x y : Labels E r} {p : Priority E r} {Δ lo : ℕ}
variable [DecidableEq E] [DecidableEq K] (q : Sheet p s x y Δ F₀ F₁)

def liveTop (lo : ℕ) := q.top + 3 * (s.deficit - (q.active lo).length)

theorem seed_count : (p.seeds s q.graph).length = s.deficit := by
  change ((List.finRange r).filterMap q.seedAt).length = _
  rw [Boundary.deficit,← List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  generalize List.finRange r = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases e : s.b₀ i <;> simp [seedAt,e,singleFlag] at ih ⊢ <;> omega

def omissions (lo : ℕ) := (q.past lo).flatMap Frozen.darkTriple

theorem liveTop_eq (lo : ℕ) : q.liveTop lo = q.top + (q.omissions lo).length := by
  have hs := q.seed_count
  rw [q.seed_split lo,List.length_append] at hs
  rw [liveTop,active_live,omissions,Frozen.dark_length]
  omega

theorem omitted (lo : ℕ) {v : Node} (h : Event.ret v ∈ q.omissions lo) :
    ∃ k : Fin r, v = .source false (p.tag (.inr k)) := by
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp h
  obtain ⟨i,k,_,_,rfl⟩ := q.past_iff.mp ha
  simp [Frozen.darkTriple,forgot] at he
  exact ⟨k,he⟩

theorem ordinary_kept (lo : ℕ) (i : Bool) (e : E) :
    Event.ret (p.node s (i,.inl e)) ∉ q.omissions lo := by
  intro h
  obtain ⟨k,hk⟩ := q.omitted lo h
  have eq := congrArg nodeKey hk
  rw [key_node] at eq
  cases p.inj (Prod.mk.inj eq).2

theorem prices_kept (lo : ℕ) (es : List Event) :
    p.editedLeft s (q.omissions lo ++ es) x = p.editedLeft s es x ∧
    p.editedRight s (q.omissions lo ++ es) y = p.editedRight s es y := by
  constructor <;> funext z <;> cases z <;>
    simp [editedLeft,editedRight,q.ordinary_kept]

theorem clocks_kept (lo : ℕ) (es : List Event) :
    p.editedPriority q.top (q.omissions lo ++ es) = p.editedPriority (q.liveTop lo) es := by
  rw [q.liveTop_eq]
  unfold editedPriority
  congr 1
  funext i g
  have hn : Event.ret (.target i g) ∉ q.omissions lo := by
    intro h
    obtain ⟨_,he⟩ := q.omitted lo h
    cases he
  by_cases hs : ∃ k, p.tag (.inr k) = g
  · simp [hn,hs,List.idxOf_append_of_notMem,Nat.add_assoc]
  · have hsrc : Event.ret (.source i g) ∉ q.omissions lo := by
      intro h
      obtain ⟨k,he⟩ := q.omitted lo h
      exact hs ⟨k,(Node.source.inj he).2.symm⟩
    simp [hn,hsrc,List.idxOf_append_of_notMem,Nat.add_assoc]

variable [DecidableEq F₀] [DecidableEq F₁]

theorem lanes_shift {a : List Seed} (ha : a ⊆ q.past lo) (top : ℕ) (es : List Event) :
    q.lane₀.run top q.b₀ (a.flatMap Frozen.darkTriple ++ es) =
      q.lane₀.run (top + (a.flatMap Frozen.darkTriple).length) q.b₀ es ∧
    q.lane₁.run top q.b₁ (a.flatMap Frozen.darkTriple ++ es) =
      q.lane₁.run (top + (a.flatMap Frozen.darkTriple).length) q.b₁ es := by
  induction a generalizing top with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i,k,lt,hi,rfl⟩ := q.past_iff.mp (ha (List.mem_cons_self ..))
    have eq := ih (fun _ h => ha (List.mem_cons_of_mem _ h)) (top+1+1+1)
    have same : q.lane₀.step (top+1+1) q.b₀ (.ret (.source false (p.tag (.inr k)))) = q.b₀ := by
      have htag : q.lane₀.sg i = p.tag (.inr k) := by
        change p.tag (q.v₀.basic i) = _
        rw [q.grid.left,hi]
      have solo : q.lane₀.solo i = true := by
        change (q.v₀.basic i).isRight = true
        rw [q.grid.left,hi]; rfl
      have side : q.lane₀.side = false := rfl
      rw [Lane.step,side,ite_eq_left rfl,← htag,lookupSlot_hit q.lane₀.coverS q.lane₀.injS]
      simp [solo]
    have same' : q.lane₁.step (top+1+1) q.b₁ (.ret (.source false (p.tag (.inr k)))) = q.b₁ := by
      have side : q.lane₁.side = true := rfl
      simp [Lane.step,side]
    have tag : Frozen.darkTriple (i.val,q.graph.part (.source false (p.tag (.inr k)))) =
        [.marker i.val,.enter false (p.tag (.inr k)),.ret (.source false (p.tag (.inr k)))] := by
      simp [Frozen.darkTriple,forgot]
    rw [List.flatMap_cons,tag,List.length_append,List.append_assoc]
    simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil,Lane.run]
    rw [show top + ((0+1+1+1) + (l.flatMap Frozen.darkTriple).length) =
      top+1+1+1+(l.flatMap Frozen.darkTriple).length by omega]
    change q.lane₀.run _ (q.lane₀.step _ q.b₀ _) _ = _ ∧
      q.lane₁.run _ (q.lane₁.step _ q.b₁ _) _ = _
    rw [same,same']
    exact eq

theorem lanes_kept (lo : ℕ) (es : List Event) :
    q.after₀ (q.omissions lo ++ es) = q.lane₀.run (q.liveTop lo) q.b₀ es ∧
    q.after₁ (q.omissions lo ++ es) = q.lane₁.run (q.liveTop lo) q.b₁ es := by
  rw [liveTop_eq]
  exact q.lanes_shift (List.Subset.refl (q.past lo)) q.top es

end WMI.GX.Net.Priority.Sheet

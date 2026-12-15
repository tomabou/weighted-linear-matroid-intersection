import WMI.GXStack

/-!
# Correctness of freezing a live ordered row during one epoch

A frozen row may contain holes or omit already spent slots. While replaying
failed calls the dictionary does not change. A source which is still live
and a target which is still unconsumed have their original prices and
priorities. These two facts suffice for both outcomes of the actual
first-unspent scan. A success ends the snapshot: the next row must use
the new dictionary, without clearing the spent mask.
-/
namespace WMI.GX.Table

variable {S T K : Type} [Field K]
variable {b d : Table S T K} {used : T → Bool} {rows : S → List T}
variable {ms : List (Move S T)} {s : S} {f : T} {l : ℕ}

structure Frozen (b d : Table S T K) (rows : S → List T) (used : T → Bool) : Prop where
  matrix : d.a = b.a
  source : ∀ u, (d.src u).edited = false → d.src u = b.src u
  target : ∀ v, used v = false → d.tgt v = b.tgt v
  cover : ∀ u v, used v = false → b.Tight u v → v ∈ rows u
  order : ∀ u, (rows u).Pairwise (fun i j => (b.tgt j).t ≤ (b.tgt i).t)

def Epoch (b d : Table S T K) (rows : S → List T) (ms : List (Move S T))
    (used : T → Bool) : Prop := d.Front ms used ∧ b.Frozen d rows used

theorem Frozen.tight_iff (h : b.Frozen d rows used)
    (hs : (d.src s).edited = false) (hf : used f = false) :
    d.Tight s f ↔ b.Tight s f := by
  simp only [Tight,h.matrix,h.source _ hs,h.target _ hf]

theorem Epoch.fresh (hd : d.Front [] used)
    (hc : ∀ u v, used v = false → d.Tight u v → v ∈ rows u)
    (ho : ∀ u, (rows u).Pairwise (fun i j => (d.tgt j).t ≤ (d.tgt i).t)) :
    d.Epoch d rows [] used := ⟨hd, rfl,fun _ _ => rfl,fun _ _ => rfl,hc,ho⟩

theorem Frozen.mark [DecidableEq T] (h : b.Frozen d rows used) (f : T) :
    b.Frozen d rows (Function.update used f true) := by
  have hx (v : T) (hv : Function.update used f true v = false) : used v = false := by
    by_cases he : v = f
    · simp [he] at hv
    · rwa [Function.update_of_ne he] at hv
  exact ⟨h.matrix,h.source,fun v hv => h.target _ (hx v hv),
    fun u v hv => h.cover u v (hx v hv), h.order⟩

theorem Frozen.lowerTarget [DecidableEq T] (h : b.Frozen d rows used)
    (hf : used f = true) (l : ℕ) : b.Frozen (d.lowerTarget f l) rows used := by
  refine ⟨h.matrix,h.source,?_,h.cover,h.order⟩
  intro v hv
  have hne : v ≠ f := by intro he; simp [he,hf] at hv
  simp only [Table.lowerTarget,Function.update_of_ne hne]
  exact h.target v hv

theorem Frozen.lowerSource [DecidableEq S] (h : b.Frozen d rows used)
    (s : S) (l : ℕ) : b.Frozen (d.lowerSource s l) rows used := by
  refine ⟨h.matrix,?_,h.target,h.cover,h.order⟩
  intro u hu
  by_cases he : u = s
  · simp [Table.lowerSource,he,Key.retire] at hu
  · simp only [Table.lowerSource,Function.update_of_ne he] at hu ⊢
    exact h.source u hu

theorem Epoch.pop [DecidableEq T] {m : Move S T} (h : b.Epoch d rows (ms ++ [m]) used)
    (l : ℕ) : b.Epoch (d.lowerTarget m.h l) rows ms used :=
  ⟨h.1.pop l,h.2.lowerTarget (h.1.marks m (by simp)) l⟩

section Scan
variable [DecidableEq K]

def candidate (b : Table S T K) (used : T → Bool) (s : S) (f : T) : Bool :=
  !used f && decide (b.a s f ≠ 0 ∧ (b.src s).p = (b.tgt f).p)

def scan (b : Table S T K) (rows : S → List T) (used : T → Bool) (s : S) :=
  (rows s).find? (candidate b used s)

theorem candidate_iff : candidate b used s f = true ↔ used f = false ∧ b.Tight s f := by
  simp [candidate,Tight]

theorem Frozen.scan_none (h : b.Frozen d rows used)
    (hs : (d.src s).edited = false) (hn : b.scan rows used s = none) :
    ∀ v, d.Tight s v → used v = true := by
  intro v hv
  by_cases hu : used v = true
  · exact hu
  have hh := Bool.eq_false_iff.mpr hu
  have ht := (h.tight_iff hs hh).mp hv
  exact False.elim ((List.find?_eq_none.mp hn _ (h.cover _ _ hh ht))
    (candidate_iff.mpr ⟨hh,ht⟩))

theorem Frozen.scan_some (h : b.Frozen d rows used)
    (hs : (d.src s).edited = false) (hf : b.scan rows used s = some f) :
    used f = false ∧ d.Tight s f ∧
      ∀ v, used v = false → d.Tight s v → (d.tgt v).t ≤ (d.tgt f).t := by
  obtain ⟨hu,ht⟩ := candidate_iff.mp (List.find?_some hf)
  refine ⟨hu,(h.tight_iff hs hu).mpr ht,?_⟩
  intro v hv he
  have ht' := (h.tight_iff hs hv).mp he
  have hm := h.cover _ _ hv ht'
  have ho := h.order s
  obtain ⟨_,as,cs,ha,hn⟩ := List.find?_eq_some_iff_append.mp hf
  rw [ha] at hm ho
  rw [h.target _ hv,h.target _ hu]
  rcases List.mem_append.mp hm with hm|hm
  · have hh := hn v hm
    have hp : candidate b used s v = true := candidate_iff.mpr ⟨hv,ht'⟩
    simp [hp] at hh
  · rcases List.mem_cons.mp hm with h|h
    · subst v; exact le_rfl
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 v h

theorem Epoch.failed (h : b.Epoch d rows ms used) (hs : (d.src s).edited = false)
    (hb : d.Below ms s) (hn : b.scan rows used s = none) : d.Dark s :=
  h.1.exhausted hb hs (h.2.scan_none hs hn)

theorem Epoch.dead [DecidableEq S] (h : b.Epoch d rows ms used)
    (hs : (d.src s).edited = false) (hb : d.Below ms s) (hn : b.scan rows used s = none)
    (hmax : ∀ v, (d.tgt v).t ≤ l) : b.Epoch (d.lowerSource s l) rows ms used :=
  ⟨h.1.dead hb hs (h.2.scan_none hs hn) hmax, h.2.lowerSource _ _⟩

theorem Epoch.reject [DecidableEq T] (h : b.Epoch d rows ms used)
    (hs : (d.src s).edited = false) (hf : b.scan rows used s = some f) :
    b.Epoch (d.lowerTarget f (d.tgt f).t) rows ms (Function.update used f true) :=
  ⟨h.1.reject (h.2.scan_some hs hf).1 _,(h.2.mark f).lowerTarget (Function.update_self _ _ _) _⟩

theorem Epoch.push [DecidableEq T] (h : b.Epoch d rows ms used)
    (hs : (d.src s).edited = false) (hb : d.Below ms s) (hf : b.scan rows used s = some f)
    (l : ℕ) : b.Epoch d rows (ms ++ [⟨s,f,l⟩]) (Function.update used f true) := by
  obtain ⟨_,ht,hmax⟩ := h.2.scan_some hs hf
  exact ⟨h.1.push hb hs ht hmax,h.2.mark f⟩

theorem Epoch.answer_live (h : b.Epoch d rows ms used)
    (hs : (d.src s).edited = false) (hf : b.scan rows used s = some f) :
    used f = false ∧ (d.tgt f).edited = false ∧ d.tgt f = b.tgt f := by
  obtain ⟨hu,ht,_⟩ := h.2.scan_some hs hf
  exact ⟨hu,((h.1.valid s f ht.1).2 ht.2).2 hs,h.2.target f hu⟩

end Scan
end WMI.GX.Table


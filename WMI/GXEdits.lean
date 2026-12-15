import WMI.GXLane

/-!
# Per-key semantics of failed returns

No pivot occurs during the epoch before completion. A source key or
target key changes exactly on its own return, except for singleton
roots, which stay unchanged. The assigned clock is the index of that
return relative to the initial upper bound.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {S T E K : Type} [Field K] [DecidableEq K] {r : ℕ}
variable {p : Priority E r} {f : Frozen} {b : Table S T K}

def retKey (top : ℕ) (es : List Event) (v : Node) (w : Key) : Key :=
  if .ret v ∈ es then w.retire (top + es.idxOf (.ret v)) else w

theorem retKey.price (top : ℕ) (es : List Event) (v : Node) (w : Key) :
    (retKey top es v w).p = if .ret v ∈ es then w.p - 1 else w.p := by
  unfold retKey
  split <;> rfl

theorem retKey.head {es : List Event} {v : Node} (top : ℕ) (w : Key)
    (once : (Event.ret v::es).count (.ret v) ≤ 1) :
    retKey (top+1) es v (w.retire top) = retKey top (.ret v::es) v w := by
  have hn : Event.ret v ∉ es := by
    simp at once
    exact List.count_eq_zero.mp once
  simp [retKey,hn]

theorem retKey.skip {e : Event} {v : Node} (top : ℕ) (es : List Event) (w : Key)
    (h : e ≠ .ret v) :
    retKey (top+1) es v w = retKey top (e::es) v w := by
  simp only [retKey,List.mem_cons,Ne.symm h,false_or,List.idxOf_cons_ne es h]
  congr 2
  omega

namespace Lane
variable [DecidableEq S] [DecidableEq T]

theorem step_src (a : Lane p f b) (top : ℕ) (d : Table S T K) (e : Event) (u : S) :
    ((a.step top d e).src u) =
    if e = .ret (.source a.side (a.sg u)) ∧ a.solo u = false
    then (d.src u).retire top else d.src u := by
  cases e <;> try rfl
  case ret v =>
    cases v with
    | target =>
      rw [step]
      split <;> try rfl
      split <;> rfl
    | source i g =>
      by_cases hi : i = a.side
      · subst i
        by_cases hg : g = a.sg u
        · subst g
          simp only [step,ite_true,lookupSlot_hit a.coverS a.injS]
          cases h : a.solo u <;> simp [Table.lowerSource]
        · simp only [step,ite_true,Event.ret.injEq,Node.source.injEq,hg,and_false,
            false_and,ite_false]
          split
          next v hv =>
            have hv' : a.sg v = g := by simpa using List.find?_some hv
            have hne : u ≠ v := by intro he; subst v; exact hg hv'.symm
            split <;> simp [Table.lowerSource,hne]
          next => rfl
      · simp [step,hi]

theorem step_tgt (a : Lane p f b) (top : ℕ) (d : Table S T K) (e : Event) (u : T) :
    ((a.step top d e).tgt u) =
    if e = .ret (.target a.side (a.tg u))
    then (d.tgt u).retire top else d.tgt u := by
  cases e <;> try rfl
  case ret v =>
    cases v with
    | source =>
      rw [step]
      split <;> try rfl
      split <;> try rfl
      split <;> rfl
    | target i g =>
      by_cases hi : i = a.side
      · subst i
        by_cases hg : g = a.tg u
        · subst g
          simp [step,lookupSlot_hit a.coverT a.injT,Table.lowerTarget]
        · simp only [step,ite_true,Event.ret.injEq,Node.target.injEq,hg,and_false,ite_false]
          split
          next v hv =>
            have hv' : a.tg v = g := by simpa using List.find?_some hv
            have hne : u ≠ v := by intro he; subst v; exact hg hv'.symm
            simp [Table.lowerTarget,hne]
          next => rfl
      · simp [step,hi]

theorem run_src (a : Lane p f b) (top : ℕ) (d : Table S T K) (es : List Event) (u : S)
    (once : es.count (.ret (.source a.side (a.sg u))) ≤ 1) :
    (a.run top d es).src u = if a.solo u then d.src u
      else retKey top es (.source a.side (a.sg u)) (d.src u) := by
  induction es generalizing top d with
  | nil => simp [run,retKey]
  | cons e es ih =>
    have hn : es.count (.ret (.source a.side (a.sg u))) ≤ 1 := by
      rw [List.count_cons] at once; omega
    rw [run,ih _ _ hn,step_src]
    cases hv : a.solo u with
    | true => simp
    | false =>
      by_cases he : e = .ret (.source a.side (a.sg u))
      · subst e
        simpa using retKey.head top (d.src u) once
      · simpa [he] using retKey.skip top es (d.src u) he

theorem run_tgt (a : Lane p f b) (top : ℕ) (d : Table S T K) (es : List Event) (u : T)
    (once : es.count (.ret (.target a.side (a.tg u))) ≤ 1) :
    (a.run top d es).tgt u = retKey top es (.target a.side (a.tg u)) (d.tgt u) := by
  induction es generalizing top d with
  | nil => simp [run,retKey]
  | cons e es ih =>
    have hn : es.count (.ret (.target a.side (a.tg u))) ≤ 1 := by
      rw [List.count_cons] at once; omega
    rw [run,ih _ _ hn,step_tgt]
    by_cases he : e = .ret (.target a.side (a.tg u))
    · subst e
      simpa using retKey.head top (d.tgt u) once
    · simpa [he] using retKey.skip top es (d.tgt u) he

end Lane
end WMI.GX.Net.Priority

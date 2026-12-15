import WMI.SearchRouteLeaf

/-!
# Composable chronological cut in a single outgoing-packet alphabet

Every recursive interval must return the requests needed by *its*
caller, not just its internal trace. We use a one-level tree
substitution: the current child can expose an event or request a
lower excursion. The returned source delimiter is the point at which
its parent's outgoing request is restored.
-/
namespace WMI.Search.Nested
open Cut Recursive RouteRAM
variable {f : Frozen} {k top : ℕ} {g : DAG} {x : Token} {v : Node} {m : Seen}
variable {p q : Skeleton} {xs : List Token} {ys : List Packet} {caps : Budget}


def bind (F : Packet → Skeleton) : Skeleton → Skeleton
 | .nil => .nil
 | .emit x => F x
 | .guard v p => .guard v (bind F p)
 | .seq p q => .seq (bind F p) (bind F q)

def Separated (cut : Cut) (F : Packet → Skeleton) : Skeleton → Prop
 | .nil => True
 | .emit x => Below cut (F x)
 | .guard v p => cut v=true ∧ Separated cut F p
 | .seq p q => Separated cut F p ∧ Separated cut F q

variable {cut' : Cut} {F : Packet → Skeleton}

theorem forest_scan {α β : Type} (P : α → Tree β) (xs ys : List α) (s : Seen) :
    scan (forest P (xs++ys)) s =
      ((scan (forest P xs) s).1 ++ (scan (forest P ys) (scan (forest P xs) s).2).1,
        (scan (forest P ys) (scan (forest P xs) s).2).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,forest,scan,ih,List.append_assoc]

theorem factor (sep : Separated cut' F p) (h l s : Seen)
    (ok : preserve cut' h l s) :
    let a := scan p h
    let b := scan (forest F a.1) l
    let c := scan (bind F p) s
    b.1=c.1 ∧ preserve cut' a.2 b.2 c.2 := by
  induction p generalizing h l s with
  | nil => exact ⟨rfl,ok⟩
  | emit a =>
    have low := through_lower (F a) sep h l s ok
    simp only [scan,forest,bind,List.append_nil]
    exact low
  | guard v p ih =>
    obtain ⟨hi,body⟩ := sep
    simp only [bind,scan]
    by_cases old : v ∈ s
    · rw [ite_eq_left old,ite_eq_left ((ok.1 _ hi).mpr old)]
      exact ⟨rfl,ok⟩
    · rw [ite_eq_right old,ite_eq_right (mt (ok.1 _ hi).mp old)]
      exact ih body _ _ _ (ok.upper v hi)
  | seq p q ih ij =>
    obtain ⟨a,state⟩ := ih sep.1 h l s ok
    obtain ⟨b',final⟩ := ij sep.2 _ _ _ state
    simp only [bind,scan,forest_scan,a,b']
    exact ⟨trivial,final⟩

theorem factor_start (sep : Separated cut' F p) (s : Seen) :
    (scan (forest F (scan p s).1) s).1 = (scan (bind F p) s).1 :=
  (factor sep s s s ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩).1

theorem sep_many {α : Type} (P : α → Skeleton) (ls : List α)
    (h : ∀ a ∈ ls, Separated cut' F (P a)) :
    Separated cut' F (forest P ls) := by
  induction ls with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    exact ⟨a,ih b⟩

theorem below_many {α : Type} (P : α → Skeleton) (ls : List α)
    (h : ∀ a ∈ ls, Below cut' (P a)) : Below cut' (forest P ls) := by
  induction ls with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    exact ⟨a,ih b⟩

theorem below_emit (cut' : Cut) (ls : List Packet) : Below cut' (forest Tree.emit ls) :=
  below_many _ _ (fun _ _ => trivial)

theorem below_high (g : DAG) (v : Node) (hv : g.hRank v < k) :
    Below (fun w => decide (k ≤ g.hRank w)) (highTree g v) := by
  induction v using highTree.induct g with
  | case1 v ih =>
    rw [highTree.eq_1]
    refine ⟨decide_eq_false (Nat.not_le_of_lt hv),
      below_many _ _ (fun _ _ => trivial),below_many _ _ ?_,below_emit _ _,trivial⟩
    exact fun w _ => ih w ((g.hDecrease _ _ w.property).trans hv)

def EquivTree {α : Type} (p q : Tree α) := ∀ s, scan p s=scan q s

theorem EquivTree.seq {α : Type} {p p' q q' : Tree α}
    (x : EquivTree p p') (y : EquivTree q q') : EquivTree (.seq p q) (.seq p' q') := by
  intro s
  simp only [scan,x _,y _]

theorem equiv_many {α β : Type} (P Q : α → Tree β) (ls : List α)
    (h : ∀ a ∈ ls, EquivTree (P a) (Q a)) : EquivTree (forest P ls) (forest Q ls) := by
  induction ls with
  | nil => intro; rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    exact a.seq (ih b)

theorem bind_many {α : Type} (F : Packet → Skeleton) (P : α → Skeleton) (xs : List α) :
    bind F (forest P xs) = forest (fun x => bind F (P x)) xs := by
  induction xs <;> simp [forest,bind, *]

theorem flat_many {α β : Type} (P : α → List β) (Q : β → Skeleton) (ls : List α) :
    EquivTree (forest (fun a => forest Q (P a)) ls) (forest Q (ls.flatMap P)) := by
  intro s
  induction ls generalizing s with
  | nil => rfl
  | cons x xs ih => rw [forest,List.flatMap_cons,forest_scan,scan.eq_4,ih]

end WMI.Search.Nested

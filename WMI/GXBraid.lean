import WMI.GXMoves
import WMI.SearchScan

/-!
# The two structural projections of a chronological search stack

The order below is proved for *every prefix*, including all failed
descents. A target push appends exactly one move on its own side;
a pending source does not add a move to either stream.
-/
namespace WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut

variable {S T E : Type} {r : ℕ} {p : Priority E r} {f : Frozen}
variable {i j : Bool} {g h : ℕ} {s t : Seen} {m n : Frozen.Marks} {e : Event}

inductive Paired : Seen → Prop
  | nil : Paired []
  | pair {i : Bool} {g h : ℕ} {s : Seen} (rest : Paired s) :
    Paired (.target i h :: .source i g :: s)

inductive Braid : Seen → Prop
  | full {s : Seen} (rest : Paired s) : Braid s
  | pending {i : Bool} {g : ℕ} {s : Seen} (rest : Paired s) : Braid (.source i g :: s)

theorem Braid.tail {v : Node} (a : Braid (v :: s)) : Braid s := by
  cases a with
  | full q => cases q; exact .pending (by assumption)
  | pending q => exact .full q

theorem Braid.source (a : Braid (.source i g :: s)) : Paired s := by
  cases a with
  | full q => cases q
  | pending q => exact q

theorem Braid.target (a : Braid (.target i h :: s)) :
    ∃ g rest, s = .source i g :: rest ∧ Paired rest := by
  cases a with
  | full q => cases q; exact ⟨_,_,rfl,by assumption⟩

structure Stair (f : Frozen) (s : Seen) (m : Frozen.Marks) : Prop where
  braid : Braid s
  order : s.Pairwise (fun a b => f.rank a < f.rank b)
  marked : ∀ v ∈ s, f.Was m v

theorem Stair.nil : Stair f [] m := ⟨.full .nil,by simp,by simp⟩

theorem Stair.add {v : Node} (a : Stair f s m) (h : f.Requested s m v)
    (hb : Braid (v::s)) : Stair f (v::s) (f.mark m v) := by
  refine ⟨hb,List.pairwise_cons.mpr ⟨?_,a.order⟩,?_⟩
  · cases s with
    | nil => simp
    | cons u s =>
      change f.nextChild m u = some v at h
      have hv := List.mem_of_find?_eq_some h
      have hadj : f.adj u v = true := by
        cases u with
        | source i g =>
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
          exact (Bool.and_eq_true _ _ |>.mp ((f.mem_row _ _ _ _).mp ht).2).1
        | target i t =>
          simp only [Frozen.kids] at hv
          split at hv
          next he => rw [List.mem_singleton.mp hv]; exact he
          next => contradiction
      have less := f.decrease _ _ hadj
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hm
      · exact less
      · exact less.trans ((List.pairwise_cons.mp a.order).1 w hm)
  · intro w hw
    rw [f.was_mark]
    exact (List.mem_cons.mp hw).imp_right (a.marked w)

theorem Stair.step (a : Stair f s m) (act : f.Action s m e t n) : Stair f t n := by
  cases act with
  | marker => exact a
  | @enter s m i g fresh req =>
    apply a.add req
    apply Braid.pending
    cases a.braid with
    | full q => exact q
    | @pending j h rest q =>
      change f.nextChild m (.source _ _) = some _ at req
      rw [Frozen.next_source] at req
      cases he : f.rowScan m j h <;> simp [he] at req
  | expose fresh scan =>
    apply a.add _ (.full (.pair a.braid.source))
    change f.nextChild _ (.source _ _) = _
    rw [Frozen.next_source,scan]; rfl
  | reject => exact a
  | win => exact a
  | pop =>
    exact ⟨a.braid.tail,a.order.tail,fun v hv => a.marked _ (List.mem_cons_of_mem _ hv)⟩

variable {ss : List S} {ts : List T} {sg : S → ℕ} {tg : T → ℕ}

def project (p : Priority E r) (side : Bool) (ss : List S) (ts : List T)
    (sg : S → ℕ) (tg : T → ℕ) (s : Seen) :=
  p.moves side ss ts sg tg s.reverse

theorem Paired.append (q : Paired s) (p : Priority E r) (i : Bool)
    (ss : List S) (ts : List T) (sg : S → ℕ) (tg : T → ℕ) (w : Seen) :
    p.moves i ss ts sg tg (s.reverse ++ w) =
      p.project i ss ts sg tg s ++ p.moves i ss ts sg tg w := by
  induction q generalizing w with
  | nil => simp [project,moves]
  | @pair j g h s q ih =>
    unfold project
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,ih,List.append_assoc,ih]
    simp only [List.singleton_append,project,moves]
    split
    · split <;> simp
    · simp

theorem Paired.source (q : Paired s) (p : Priority E r) (i : Bool)
    (ss : List S) (ts : List T) (sg : S → ℕ) (tg : T → ℕ) (j : Bool) (g : ℕ) :
    p.project i ss ts sg tg (.source j g :: s) = p.project i ss ts sg tg s := by
  rw [project,List.reverse_cons,q.append]
  simp [moves]

theorem Paired.own (q : Paired s) (p : Priority E r) (i : Bool)
    (cs : ∀ a, a ∈ ss) (ct : ∀ b, b ∈ ts)
    (hs : Function.Injective sg) (ht : Function.Injective tg) (a : S) (b : T) :
    p.project i ss ts sg tg (.target i (tg b) :: .source i (sg a) :: s) =
    p.project i ss ts sg tg s ++ [⟨a,b,p.t (!i) (sg a)+1⟩] := by
  rw [project,List.reverse_cons,List.reverse_cons,List.append_assoc,q.append]
  simp [moves,lookupSlot_hit cs hs,lookupSlot_hit ct ht]

theorem Paired.other (q : Paired s) (p : Priority E r) (hne : j ≠ i)
    (ss : List S) (ts : List T) (sg : S → ℕ) (tg : T → ℕ) (g h : ℕ) :
    p.project i ss ts sg tg (.target j h :: .source j g :: s) =
    p.project i ss ts sg tg s := by
  rw [project,List.reverse_cons,List.reverse_cons,List.append_assoc,q.append]
  simp [moves,hne]

theorem projected_target {w : Table.Move S T}
    (hw : w ∈ p.project i ss ts sg tg s) : Node.target i (tg w.h) ∈ s := by
  suffices ∀ vs, w ∈ p.moves i ss ts sg tg vs → Node.target i (tg w.h) ∈ vs by
    exact List.mem_reverse.mp (this _ hw)
  intro vs
  induction vs using moves.induct p i ss ts sg tg with
  | case1 j g l h rest he a b hb ha ih =>
    rw [moves]
    simp only [ite_eq_left he,ha,hb]
    intro hn
    rcases List.mem_cons.mp hn with rfl|hm
    · have htag : tg b = h := by simpa using List.find?_some hb
      simp [he.2,htag]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hm))
  | case2 j g l h rest he bad ih =>
    rw [moves]
    simp only [ite_eq_left he]
    exact fun hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hm))
  | case3 j g l h rest he ih =>
    rw [moves]
    simp only [ite_eq_right he]
    exact fun hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hm))
  | case4 t ht =>
    rw [moves.eq_2 _ _ _ _ _ _ _ ht]
    simp

end WMI.GX.Net.Priority

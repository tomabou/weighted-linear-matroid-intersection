import WMI.SearchNestedDriver

/-!
# Decoding chronological query orientation without per-label lookup

A request has just the tag 20 and the label. Its side is already in
the next record, the matching source return. Neither record consumes a
cap, so clipping cannot sever them. In particular no input assumption
that a request has an extra side word is needed.
-/
namespace WMI.Search.Dual
open WMI.RAM WMI.Search.Cut WMI.Search.Cross WMI.Search.Splice
variable {b p d n q k l j h c a r : ℕ} {s t u : State b}
variable {f : Frozen} {caps : Budget} {x : Packet} {xs : List Token} {ys zs : List Packet}
variable {i : Bool} {v : Node} {rs : Parts} {C : Slots b} {prior : Seen}

def Pair : Packet → List Packet → Prop
 | .row (.source i g),ys => ∃ zs, ys=.frame (.ret (.source i g))::zs
 | .row (.target ..),_ => False
 | _,_ => True

def Paired : List Packet → Prop
 | [] => True
 | x::xs => Pair x xs ∧ Paired xs

theorem Paired.append (l : Paired ys) (r : Paired zs) : Paired (ys++zs) := by
  induction ys with
  | nil => exact r
  | cons x xs ih =>
    refine ⟨?_,ih l.2⟩
    rcases x with _|_|(_|_) <;> first | trivial | exact False.elim (show False from l.1) | skip
    obtain ⟨vs,rfl⟩ := l.1
    exact ⟨_,rfl⟩

theorem Paired.clip (h : Paired ys) (caps : Budget) :
    Paired (Search.clip Packet.cost caps ys) := by
  induction ys generalizing caps with
  | nil => trivial
  | cons x xs ih =>
    rw [clip_cons]
    refine ⟨?_,?_⟩
    · rcases x with _|_|(_|_) <;> first | trivial | exact False.elim (show False from h.1) | skip
      obtain ⟨vs,rfl⟩ := h.1
      exact ⟨_,rfl⟩
    · split
      · trivial
      · exact ih h.2 _

def Regular (p : Skeleton) := ∀ m, Paired (Search.scan p m).1

theorem Regular.many {α : Type} (P : α → Skeleton) (as : List α)
    (h : ∀ x ∈ as, Regular (P x)) : Regular (forest P as) := by
  intro m
  induction as generalizing m with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    exact (a m).append (ih b _)

theorem Regular.seq {p q : Skeleton} (h : Regular p) (r : Regular q) :
    Regular (.seq p q) := fun m => (h m).append (r _)

theorem Regular.high (f : Frozen) (v : Node) : Regular (highTree f.dag v) := by
  induction v using highTree.induct f.dag with
  | case1 v ih =>
    rw [highTree.eq_1]
    intro m
    rw [Search.scan]
    split
    · trivial
    · apply Paired.append
      · exact Regular.many (fun e => .emit (.frame e)) _ (fun _ _ _ => ⟨trivial,trivial⟩) _
      · apply Paired.append
        · exact Regular.many _ _ (fun w _ => ih w) _
        · cases v with
          | source i g => exact ⟨⟨_,rfl⟩,trivial,trivial⟩
          | target i g =>
            rw [Graph.queries]
            split <;> first | exact ⟨trivial,trivial⟩ | exact ⟨trivial,trivial,trivial⟩

theorem paired (f : Frozen) (xs : List Token) (caps : Budget) :
    Paired (Nested.result f xs caps) := by
  apply Paired.clip
  apply Regular.many _ _ ?_ []
  intro x _
  cases x with
  | keep => exact fun _ => ⟨trivial,trivial⟩
  | plain v | cross v =>
    rw [Atom.forestHigh,Atom.highCall]
    split
    · exact Regular.high f v
    · exact fun _ => ⟨trivial,trivial⟩

def side : Node → Bool
 | .source i _ | .target i _ => i

def inputs (i : Bool) (ys : List Packet) :=
  (Mask.queries ys).filter fun v => side v == i

def targets (f : Frozen) (i : Bool) :=
  f.dag.columns.filter fun v => side v == i

theorem slab {f : Frozen} (v : Node) :
    table (targets f (side v)) f.dag.support v = table f.dag.columns f.dag.support v := by
  rw [targets,table,table,List.filter_filter]
  apply List.filter_congr
  intro x _
  rcases v with ⟨a,g⟩|⟨a,g⟩ <;> rcases x with ⟨d,k⟩|⟨d,k⟩ <;>
    cases a <;> cases d <;> simp [Graph.support,side]

end WMI.Search.Dual

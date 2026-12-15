import WMI.SearchTreeMass

/-! # Recursive tape and candidate widths through both clipped branches -/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

theorem paid_tokens (closed : Closed f V) (all : ∀ x∈xs, AllIn V x) :
    Pays V f (forest (Atom.forestHigh f) xs) (xs.length*1) := by
  refine paid_forest _ _ ?_
  intro x hx
  have mem := all _ hx
  cases x with
  | keep e => exact paid_emit trivial
  | plain v | cross v =>
    change Pays V f (Atom.highCall f v) 1
    rw [Atom.highCall]
    split
    · intro m
      obtain ⟨h,h'⟩ := paid_vertex closed (v:=v) mem m
      exact ⟨by omega,h'⟩
    · rename_i low
      exact paid_emit ⟨mem,Nat.lt_of_not_ge low⟩

theorem tape (closed : Closed f V) (all : ∀ x∈xs, AllIn V x) (caps : Budget) :
    (Nested.result f xs caps).length≤4*V.length+xs.length ∧
      ∀ a∈Nested.result f xs caps, Ticket V f a := by
  obtain ⟨bound,yes⟩ := paid_tokens closed all []
  have sub := Recursive.clip_sublist Packet.cost caps (scan (forest (Atom.forestHigh f) xs) []).1
  unfold Nested.result
  refine ⟨sub.length_le.trans ?_,fun a ha => yes _ (sub.subset ha)⟩
  simp only [free,List.not_mem_nil,not_false_eq_true,decide_true,List.filter_true,
    Nat.mul_one] at bound
  omega

theorem projected {P : Node → Prop} {x : Token}
    (hx : x ∈ pull (active f.rank f.cut) i xs)
    (base : ∀ t∈xs, ∀ v, t=.plain v ∨ t=.cross v → P v) (v : Node)
    (node : x=.plain v ∨ x=.cross v) :
    P v ∧ f.cut≤f.rank v := by
  induction xs generalizing i with
  | nil => cases List.mem_singleton.mp hx;simp at node
  | cons y ys ih =>
    obtain ⟨hy,hs⟩ := List.forall_mem_cons.mp base
    rw [pull] at hx
    split at hx
    · rename_i hi
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|more
      · simp at node
      · refine ⟨hy _ node,?_⟩
        rcases node with rfl|rfl <;> exact of_decide_eq_true hi
      · exact ih more hs
    · exact ih hx hs

def permitted (V : Seen) (f : Frozen) (top : ℕ) : Token → Prop
  | .keep _ => True
  | .plain v | .cross v => v∈V ∧ f.cut≤f.rank v ∧ f.rank v<top

theorem call_valid (lo : ∀ x∈xs, AllIn V x) (hi : ∀ x∈xs, Atom.Limited f k x) :
    ∀ x∈Nested.calls f xs, permitted V f k x := by
  intro x hx
  have ok : ∀ t∈xs, ∀ v, t=.plain v ∨ t=.cross v → v∈V ∧ f.rank v<k := by
    intro t ht v h
    rcases h with rfl|rfl <;> exact ⟨lo _ ht,hi _ ht⟩
  cases x with
  | keep => trivial
  | plain v | cross v =>
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := projected (f:=f) hx ok v (by simp)
    exact ⟨h₁,h₃,h₂⟩

theorem calls_bound (f : Frozen) (xs : List Token) :
    (Nested.calls f xs).length≤2*xs.length+1 := by
  rw [Nested.calls,pull_len]
  have h := List.countP_le_length (p:=active f.rank f.cut) (l:=xs)
  omega

def remaining (cols : Seen) (support : Support) (prior : Seen) :=
  (cols.filter (fun x => !(prior.any (fun j => support j x)))).length

theorem removes (cols : Seen) (support : Support) (prior : Seen) (v : Node) :
    ((table cols support v).filter (fun x => !(prior.any (fun j => support j x)))).length
      + remaining cols support (v::prior)=remaining cols support prior := by
  induction cols with
  | nil => rfl
  | cons x xs ih =>
    cases a : support v x <;> cases b : prior.any (fun j => support j x) <;>
      simp [remaining,table,a,b] at * <;> omega

theorem first_space (cols : Seen) (support : Support) (prior : Seen) (ys : List Packet) :
    (firstRows cols support prior ys).length ≤ ys.length+remaining cols support prior := by
  induction ys generalizing prior with
  | nil => simp [firstRows]
  | cons x xs ih =>
    cases x with
    | frame | seed =>
      simp only [firstRows,List.length_cons]
      exact Nat.succ_le_succ (ih prior) |>.trans (by omega)
    | row v =>
      rw [firstRows,List.length_append,List.length_map,List.length_cons]
      have a := ih (v::prior)
      have b := removes cols support prior v
      omega

theorem across (closed : Closed f V)
    (good : ∀ z ∈ ys, Ticket V f z) (prior : Seen) :
    ∀ x ∈ firstRows f.dag.columns f.dag.support prior ys, AllIn V x := by
  induction ys generalizing prior with
  | nil => simp [firstRows]
  | cons y ys ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp good
    cases y with
    | frame => exact List.forall_mem_cons.mpr ⟨trivial,ih hs _⟩
    | seed => exact List.forall_mem_cons.mpr ⟨h.1,ih hs _⟩
    | row v =>
      intro x hx
      rw [firstRows,List.mem_append] at hx
      rcases hx with h|h
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
        have edge := (List.mem_filter.mp (List.mem_filter.mp hz).1).2
        cases v with
        | source i k =>
          cases z with
          | target j t =>
            obtain ⟨same,arc⟩ := Bool.and_eq_true _ _ |>.mp edge
            have : i=j := of_decide_eq_true (by simpa using same)
            subst j
            exact closed _ _ ((Bool.and_eq_true _ _).mp arc).1
          | source => contradiction
        | target => contradiction
      · exact ih hs _ _ h

end WMI.Search.Build

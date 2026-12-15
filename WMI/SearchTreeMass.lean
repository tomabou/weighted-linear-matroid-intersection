import WMI.SearchBuildInstall

/-!
# Space and provenance of a recursive projected tape

The potentials below are used to reserve scratch, not to charge time.
Only calls and emitted packets are timed. Each first visit removes at
least one unspent vertex from a finite inventory. No expanded recursion
tree, intermediate graph or result list is supplied to the traversal.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

def Closed (f : Frozen) (V : Seen) : Prop := ∀ x y, f.adj x y=true → y∈V

def free (V seen : Seen) := (V.filter (fun v => decide (v∉seen))).length

theorem free_decrease (V seen : Seen) (h : v∈V) (new : v∉seen) :
    free V (v::seen)+1≤free V seen := by
  suffices ∀ (xs : Seen), free xs (v::seen)+(if v∈xs then 1 else 0)≤free xs seen by
    simpa only [ite_eq_left h] using this V
  intro xs
  induction xs with
  | nil => simp [free]
  | cons x xs ih =>
    by_cases eq : v=x
    · subst x
      simp only [free,List.filter_cons,List.mem_cons,true_or,not_true_eq_false,decide_false,
        Bool.false_eq_true,ite_false,new,not_false_eq_true,decide_true,ite_true,
        List.length_cons] at ih ⊢
      split at ih <;> omega
    · simp only [free,List.filter_cons,List.mem_cons,eq,Ne.symm eq,false_or] at ih ⊢
      split <;> first | omega | simp only [List.length_cons];omega

def AllIn (V : Seen) : Token → Prop
  | .keep _ => True
  | .plain v | .cross v => v∈V

def Ticket (V : Seen) (f : Frozen) : Packet → Prop
  | .frame _ => True
  | .seed v => v∈V ∧ f.rank v<f.cut
  | .row v => v∈V

def Pays (V : Seen) (f : Frozen) (x : Skeleton) (credit : ℕ) :=
  ∀ m, (scan x m).1.length+4*free V (scan x m).2 ≤ 4*free V m+credit ∧
    ∀ a∈(scan x m).1, Ticket V f a

variable {ξ ζ : Skeleton} {w : Packet}

theorem Pays.plus (X : Pays V f ξ k) (Y : Pays V f ζ l) : Pays V f (.seq ξ ζ) (k+l) := by
  intro seen
  obtain ⟨h,x⟩ := X seen
  obtain ⟨h',y⟩ := Y (scan ξ seen).2
  simp only [scan,List.length_append]
  refine ⟨by omega,?_⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (x a) (y a)

theorem paid_emit (h : Ticket V f w) : Pays V f (.emit w) 1 := by
  intro seen
  refine ⟨by simp only [scan,List.length_singleton];omega,?_⟩
  intro a ha;cases List.mem_singleton.mp ha;exact h

theorem paid_guard (h : Pays V f ξ k) (size : k≤4) (has : v∈V) :
    Pays V f (.guard v ξ) 0 := by
  intro seen
  rw [scan]
  split
  · exact ⟨by simp,by simp⟩
  · rename_i new
    have drops := free_decrease V seen has new
    exact ⟨by have := (h (v::seen)).1;omega,(h (v::seen)).2⟩

theorem paid_forest {α : Type} (P : α → Skeleton) (as : List α)
    (h : ∀ x∈as, Pays V f (P x) k) : Pays V f (forest P as) (as.length*k) := by
  induction as with
  | nil => intro m; simp [forest,scan]
  | cons x xs ih =>
    obtain ⟨a,r⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact a.plus (ih r)

theorem adjacent {w' : Node} (h : v ∈ f.dag.highChildren w') : f.adj w' v=true := by
  cases w' with
  | source i g =>
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp h
    exact ((Bool.and_eq_true _ _).mp ((f.mem_row _ _ _ _).mp mem).2).1
  | target i g =>
    by_cases pa : f.mate i g=true
    · by_cases here : f.cut≤f.rank (.source (!i) g)
      · simp [Graph.highChildren,Frozen.dag,Frozen.graph,pa,here] at h
        subst v;exact pa
      · simp [Graph.highChildren,Frozen.dag,Frozen.graph,pa,here] at h
    · simp [Graph.highChildren,Frozen.dag,Frozen.graph,pa] at h

theorem paid_vertex (closed : Closed f V) (hv : v∈V) : Pays V f (highTree f.dag v) 0 := by
  induction v using highTree.induct f.dag with
  | case1 v ih =>
    rw [highTree.eq_1]
    have sons := paid_forest (k:=0)
      (fun w : {w // w ∈ f.dag.highChildren v} => highTree f.dag w.val)
      (f.dag.highChildren v).attach
      (fun w _ => ih w (closed _ _ (adjacent w.property)))
    have queries : ∀ x∈f.dag.queries v, Ticket V f x := by
      intro x hx
      cases v with
      | source i g => cases List.mem_singleton.mp hx;exact hv
      | target i g =>
        by_cases mate : f.mate i g=true
        · by_cases hi : f.cut≤f.rank (.source (!i) g)
          · simp [Graph.queries,Frozen.dag,Frozen.graph,mate,hi] at hx
          · simp [Graph.queries,Frozen.dag,Frozen.graph,mate,hi] at hx
            subst x;exact ⟨closed _ _ mate,Nat.lt_of_not_ge hi⟩
        · simp [Graph.queries,Frozen.dag,Frozen.graph,mate] at hx
    refine paid_guard ((paid_forest (fun e => Tree.emit (.frame e)) _
      (fun _ _ => paid_emit trivial)).plus (sons.plus ((paid_forest Tree.emit _
        (fun x h => paid_emit (queries x h))).plus (paid_emit (w:=.frame (.ret v)) trivial)))) ?_ hv
    cases v with
    | source => simp [opening,Graph.queries]
    | target i g =>
      simp only [opening,Graph.queries,Nat.mul_zero,Nat.mul_one]
      split <;> split <;> simp <;> split <;> simp

end WMI.Search.Build

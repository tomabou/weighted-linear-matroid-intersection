import WMI.SearchAtomLoop

/-! # Atomic upper calls refine the original chronological high forest -/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}

open Cut
variable {f : Frozen} {top : ℕ} {i : Bool}

def highMode (f : Frozen) (v : Node) : Mode :=
  match v with
  | .source i _ => if f.cut ≤ f.rank v then .src i else .defer false i
  | .target i g =>
    if f.cut ≤ f.rank v then
      if f.mate i g then
        if f.cut ≤ f.rank (.source (!i) g) then .pair i else .delay i
      else .leaf i
    else .defer true i

def Silent (f : Frozen) (top : ℕ) :=
  ∀ i g, f.cut ≤ f.rank (.source i g) → f.rank (.source i g) < top →
      f.dag.highRow i g = []

theorem nodes {α : Type} (xs : List Node) (F : Node → Tree α) :
    forest (fun w : {w // w ∈ xs} => F w.val) xs.attach = forest F xs := by
  have eq {β : Type} (ys : List β) (u : β → Node) :
      forest (fun w => F (u w)) ys = forest F (ys.map u) := by
    induction ys <;> simp [forest, *]
  rw [eq xs.attach (fun w => w.val)]
  simp

theorem quiet (h : Silent f top) (lo : f.cut ≤ f.rank (.source i g))
    (hi : f.rank (.source i g) < top) :
    scan (highTree f.dag (.source i g)) m = scan (source true i g) m := by
  rw [highTree.eq_1,nodes]
  have no : f.dag.highChildren (.source i g) = [] := by
    rw [Graph.highChildren,h _ _ lo hi];rfl
  simp [no,opening,Graph.queries,forest,scan,source]

theorem high_target (h : Silent f top) (lo : f.cut ≤ f.rank (.target i g))
    (hi : f.rank (.target i g) < top) :
    scan (highTree f.dag (.target i g)) m =
      scan (template true g (highMode f (.target i g))) m := by
  rw [highTree.eq_1,nodes]
  have defn : f.dag.highMate i g =
      if f.mate i g then some (if f.cut ≤ f.rank (.source (!i) g) then .inl g else .inr g)
      else none := rfl
  by_cases hit : f.mate i g = true
  · by_cases local' : f.cut ≤ f.rank (.source (!i) g)
    · have under := (f.decrease _ _ hit).trans hi
      simp [Graph.highChildren,Graph.queries,opening,defn,highMode,lo,hit,local',template,target,
        forest,scan,quiet h local' under]
    · simp [Graph.highChildren,Graph.queries,opening,defn,highMode,lo,hit,local',template,target,
        forest,scan]
  · cases i <;> simp [Graph.highChildren,Graph.queries,opening,defn,highMode,lo,hit,
      template,target,forest,scan]

def highCall (f : Frozen) (v : Node) : Skeleton :=
  if f.cut ≤ f.rank v then highTree f.dag v else .emit (.seed v)

theorem high_exact (h : Silent f top) (hi : f.rank v < top) :
    scan (highCall f v) m = scan (template true (Parser.label v) (highMode f v)) m := by
  rw [highCall]
  split
  · rename_i lo
    cases v with
    | source i g =>
      rw [quiet h lo hi,highMode,ite_eq_left lo];rfl
    | target i g => exact high_target h lo hi
  · rename_i low
    cases v <;> simp [highMode,low,template,Parser.label]


def forestHigh (f : Frozen) : Token → Skeleton
 | .keep e => .emit (.frame e)
 | .plain v | .cross v => highCall f v

def Limited (f : Frozen) (top : ℕ) : Token → Prop
 | .keep _ => True
 | .plain v | .cross v => f.rank v < top

theorem high_forest (h : Silent f top) (safe : ∀ x ∈ ts, Limited f top x) :
    discover true (highMode f) ts m = scan (forest (forestHigh f) ts) m := by
  unfold discover
  induction ts generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp safe
    have he : scan (term true (highMode f) x) m = scan (forestHigh f x) m := by
      cases x with
      | keep => rfl
      | plain v | cross v => exact (high_exact h (v:=v) ok).symm
    rw [forest,forest,scan.eq_4,scan.eq_4,he,ih rest]

theorem from_mixed (h : Silent f top) (safe : ∀ x ∈ ts, Limited f top x)
    (inp : Args J s p d (highMode f) ts m) :
    let z := scan (forest (forestHigh f) ts) m
    ∃ t k, Exec (code true) s k t ∧ k ≤ 109*ts.length+3 ∧ Out J s t d z.1 ∧
      (t.reg 3).val = z.1.length ∧ Marks J t z.2 := by
  rw [← high_forest h safe]
  exact exec inp _

end WMI.Search.Atom

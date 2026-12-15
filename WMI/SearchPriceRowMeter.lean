import WMI.SearchPriceInventory

/-! A query is paid by a previously unused source in the actual rank
interval. Delayed seeds and route markers do not consume source credit. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Recursive
variable {V : Seen} {f : Frozen} {i : Bool} {top lo : ℕ} {v : Node}
variable {a : Packet} {P Q : Skeleton} {c d : ℕ}

def sourceSide (i : Bool) : Node → Bool
  | .source j _ => i == j
  | .target .. => false

def onInterval (f : Frozen) (top : ℕ) (i : Bool) (V : Seen) :=
  V.filter (fun v => sourceSide i v && decide (f.cut ≤ f.rank v ∧ f.rank v < top))

def RowPays (U : Seen) (i : Bool) (P : Skeleton) (c : ℕ) :=
  ∀ m, (scan P m).1.countP (rowSide i) + free U (scan P m).2 ≤ free U m+c

theorem RowPays.seq {U : Seen} (p : RowPays U i P c) (q : RowPays U i Q d) :
    RowPays U i (.seq P Q) (c+d) := by
  intro m
  have A := p m
  have B := q (scan P m).2
  simp only [scan.eq_4,List.countP_append]
  omega

theorem RowPays.emit (U : Seen) (i : Bool) (a : Packet) :
    RowPays U i (.emit a) ((rowSide i a).toNat) := by
  intro m
  simp [scan,List.countP_cons]
  cases rowSide i a <;> simp [Nat.add_comm]

theorem filter_length_mono {α : Type} (ls : List α) {p q : α → Bool}
    (ok : ∀ a, p a = true → q a = true) : (ls.filter p).length ≤ (ls.filter q).length := by
  induction ls with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> cases hq : q a <;> simp only [List.filter_cons,hp,hq,Bool.false_eq_true,
      ite_false,ite_true,List.length_cons]
    all_goals try omega
    exact Bool.noConfusion ((ok a hp).symm.trans hq)

theorem RowPays.guard {U : Seen} (p : RowPays U i P c)
    (credit : c=0 ∨ (c≤1 ∧ v∈U)) : RowPays U i (.guard v P) 0 := by
  intro m
  rw [scan]
  split
  · simp
  · rename_i fresh
    have A := p (v::m)
    rcases credit with rfl|⟨bound,mem⟩
    · have z : free U (v::m) ≤ free U m := by
        unfold free
        apply filter_length_mono
        intro x
        simp only [decide_eq_true_eq,List.mem_cons,not_or]
        exact And.right
      omega
    · have := free_decrease U m mem fresh
      omega

theorem RowPays.forest {α : Type} {U : Seen} (s : List α) (F : α → Skeleton)
    (ok : ∀ a ∈ s, RowPays U i (F a) 0) : RowPays U i (Search.forest F s) 0 := by
  induction s with
  | nil => intro m; change 0+free U m≤free U m+0; omega
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    exact a.seq (ih b)

theorem RowPays.frames {U : Seen} (ls : List Event) :
    RowPays U i (Search.forest (fun e => Tree.emit (.frame e)) ls) 0 :=
  .forest _ _ (fun _ _ => .emit _ _ _)

theorem row_paid_vertex (closed : Closed f V) (mem : v∈V)
    (lower : f.cut ≤ f.rank v) (upper : f.rank v < top) :
    RowPays (onInterval f top i V) i (highTree f.dag v) 0 := by
  induction v using highTree.induct f.dag with
  | case1 v ih =>
    rw [highTree.eq_1]
    have sons : RowPays (onInterval f top i V) i
        (forest (fun w : {w // w ∈ f.dag.highChildren v} => highTree f.dag w.val)
          (f.dag.highChildren v).attach) 0 :=
      RowPays.forest _ _ (fun w _ => ih w (closed _ _ (adjacent w.property))
        (Nested.children w.property) ((f.dag.hDecrease _ _ w.property).trans upper))
    have start : RowPays (onInterval f top i V) i
        (forest (fun e => Tree.emit (.frame e)) (opening (fun i t => (f.dag.highMate i t).isSome) v)) 0 := RowPays.frames _
    have last : RowPays (onInterval f top i V) i (Tree.emit (.frame (.ret v))) 0 :=
      RowPays.emit _ _ _
    cases v with
    | source j g =>
      have mid : RowPays (onInterval f top i V) i (forest Tree.emit
          (f.dag.queries (.source j g))) ((rowSide i (.row (.source j g))).toNat) := by
        rw [Graph.queries,forest]
        exact (RowPays.emit _ _ _).seq (RowPays.forest ([] : List Packet) Tree.emit (by simp))
      apply (start.seq (sons.seq (mid.seq last))).guard
      cases side : rowSide i (.row (.source j g)) with
      | false => exact Or.inl rfl
      | true =>
        exact Or.inr ⟨by decide,List.mem_filter.mpr ⟨mem,by
          simpa [sourceSide,rowSide,lower,upper,BEq.comm] using side⟩⟩
    | target j g =>
      have mid : RowPays (onInterval f top i V) i (forest Tree.emit
          (f.dag.queries (.target j g))) 0 := by
        apply RowPays.forest
        intro z hz
        have E : rowSide i z=false := by
          simp only [Graph.queries] at hz
          split at hz <;> simp_all [rowSide]
        have P := RowPays.emit (onInterval f top i V) i z
        rw [E] at P
        exact P
      exact (start.seq (sons.seq (mid.seq last))).guard (.inl rfl)

theorem interval_quotas (closed : Closed f V) (xs : List Token)
    (mem : ∀ x∈xs, AllIn V x) (high : ∀ x∈xs, Atom.Limited f top x) (caps : Budget) :
    (Dual.inputs i (Nested.result f xs caps)).length ≤ (onInterval f top i V).length := by
  have H : RowPays (onInterval f top i V) i (forest (Atom.forestHigh f) xs) 0 := by
    apply RowPays.forest
    intro x hx
    have inV := mem x hx
    have under := high x hx
    cases x with
    | keep e => exact RowPays.emit _ _ _
    | plain v | cross v =>
      change RowPays (onInterval f top i V) i (Atom.highCall f v) 0
      rw [Atom.highCall]
      split
      · exact row_paid_vertex closed inV ‹_› under
      · exact RowPays.emit _ _ _
  have B := H []
  have P := Quota.physical (Dual.paired f xs caps) i
  rw [P]
  have C := (Recursive.clip_sublist Packet.cost caps (scan (forest (Atom.forestHigh f) xs) []).1).countP_le (p:=rowSide i)
  have D : free (onInterval f top i V) []=(onInterval f top i V).length := by simp [free]
  rw [D] at B
  exact C.trans (by omega)

end WMI.Search.Build

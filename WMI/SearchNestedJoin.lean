import WMI.SearchNestedPart
import WMI.SearchRows

/-! # Reassembling the ordered children at every recursive call -/
namespace WMI.Search.Nested
open Cut Recursive RouteRAM
variable {f : Frozen} {k top : ℕ} {g : DAG} {x : Token} {v : Node} {m : Seen}
variable {p q : Skeleton} {xs : List Token} {ys : List Packet} {caps : Budget}

variable {i : Bool} {a : ℕ} {w : Node}
open Atom

def Ordered (f : Frozen) := f.cols.Pairwise (fun a b => f.rank b ≤ f.rank a)

theorem Ordered.high_order (h : Ordered f) (k : ℕ) : Ordered (high f k) :=
  List.Pairwise.filter _ h

theorem cut_row (h : Ordered f) (k : ℕ) (i : Bool) (a : ℕ) :
    (high f k).dag.highChildren (.source i a) ++
      table (high f k).dag.columns f.dag.support (.source i a) =
      f.dag.highChildren (.source i a) := by
  let cols := (high f k).cols
  change (f.row (cols.filter (fun v => decide (k ≤ f.rank v))) i a).map (Node.target i) ++
    table (cols.filter (fun v => decide (f.rank v < k))) f.dag.support (.source i a) =
      (f.row cols i a).map (Node.target i)
  rw [WMI.GX.Net.Priority.row_table,WMI.GX.Net.Priority.row_table]
  unfold table
  rw [← List.filter_append]
  exact congrArg (List.filter _) (WMI.GX.Net.Priority.append_split
    (l:=cols) (rank:=f.rank) (h.high_order k) k)

theorem front (f : Frozen) (k : ℕ) (v : Node) :
    EquivTree
      (bind (inject f k) (forest (fun e => .emit (.frame e))
        (opening (fun i t => ((high f k).dag.highMate i t).isSome) v)))
      (forest (fun e => .emit (.frame e)) (opening (fun i t => (f.dag.highMate i t).isSome) v)) := by
  have paired (i : Bool) (t : ℕ) :
      ((high f k).dag.highMate i t).isSome = (f.dag.highMate i t).isSome := by
    have hm : (high f k).mate i t=f.mate i t := rfl
    by_cases hit : f.mate i t = true <;> simp [Frozen.dag,Frozen.graph,hm,hit]
  simp only [paired]
  intro s
  cases v with
  | source => rfl
  | target i t => rw [opening];split <;> first | rfl | split <;> rfl

theorem inject_row (f : Frozen) (k : ℕ) (w : Node) :
    EquivTree (inject f k (.row w))
      (forest (highTree f.dag) (table (high f k).dag.columns f.dag.support w)) := by
  have rows {ls : List Node} :
      forest (expand f) (ls.map Token.cross) = forest (fun v => expand f (.cross v)) ls := by
    induction ls <;> simp [forest, *]
  rw [inject,series,Packet.tokens,rows]
  apply equiv_many
  intro v hv s
  have lo := (bounds hv).1
  rw [expand,mixed,active,ite_eq_left (decide_eq_true lo), forestHigh,highCall,ite_eq_left lo]

theorem inject_seed (f : Frozen) (k : ℕ) (v : Node) :
    EquivTree (inject f k (.seed v)) (highCall f v) := by
  intro s
  by_cases ok : f.cut ≤ f.rank v <;>
    simp [inject,series,Packet.tokens,forest,scan,expand,mixed,active,ok,forestHigh,highCall,RouteRAM.passive]

theorem EquivTree.guard {p q : Skeleton} (h : EquivTree p q) (v : Node) :
    EquivTree (.guard v p) (.guard v q) := by
  intro s
  simp only [scan,h _]

theorem EquivTree.trans {p q r : Skeleton} (h : EquivTree p q) (j : EquivTree q r) :
    EquivTree p r := fun s => (h s).trans (j s)

def tail (f : Frozen) (v : Node) : Skeleton :=
  .seq (forest Tree.emit (f.dag.queries v)) (.emit (.frame (.ret v)))

theorem back (h : Ordered f) (le : f.cut ≤ k) (v : Node) :
    EquivTree (.seq (forest (highTree f.dag) ((high f k).dag.highChildren v))
      (bind (inject f k) (tail (high f k) v)))
      (.seq (forest (highTree f.dag) (f.dag.highChildren v)) (tail f v)) := by
  intro s
  cases v with
  | source i a =>
    rw [←cut_row h k i a]
    simp only [tail,Graph.queries,forest,scan,bind,inject_row _ _ _ _,forest_scan,List.append_nil,
      List.append_assoc]
    rfl
  | target i t =>
    have hm : (high f k).mate i t=f.mate i t := rfl
    by_cases hit : f.mate i t = true
    · by_cases upper : k ≤ f.rank (.source (!i) t)
      · have ok := le.trans upper
        simp only [tail,Graph.highChildren,Graph.queries,Frozen.dag,Frozen.graph,hm,hit,
          ite_true,show (high f k).cut=k from rfl,show (high f k).rank=f.rank from rfl,upper,ok]
        rfl
      · simp only [tail,Graph.highChildren,Graph.queries,Frozen.dag,Frozen.graph,hm,hit,
          ite_true,show (high f k).cut=k from rfl,show (high f k).rank=f.rank from rfl,upper,
          ite_false,forest,bind,scan,inject_seed _ _ _ _,List.append_nil,List.nil_append]
        by_cases mid : f.cut ≤ f.rank (.source (!i) t) <;>
          simp only [mid,ite_true,ite_false,forest,scan,highCall,List.append_nil,List.nil_append] <;> rfl
    · simp only [tail,Graph.highChildren,Graph.queries,Frozen.dag,Frozen.graph,hm,hit]
      rfl


theorem bind_high (h : Ordered f) (le : f.cut ≤ k) (v : Node) :
    EquivTree (bind (inject f k) (highTree (high f k).dag v)) (highTree f.dag v) := by
  induction v using highTree.induct (high f k).dag with
  | case1 v ih =>
    have child :
        EquivTree (bind (inject f k) (forest (highTree (high f k).dag)
          ((high f k).dag.highChildren v)))
          (forest (highTree f.dag) ((high f k).dag.highChildren v)) := by
      rw [bind_many]
      exact equiv_many _ _ _ (fun w hw => ih ⟨w,hw⟩)
    rw [highTree.eq_1 (v:=v),highTree.eq_1 (g:=f.dag) (v:=v),Atom.nodes,Atom.nodes,
      bind,bind,bind]
    exact ((front f k v).seq
      ((child.seq (q':=bind (inject f k) (tail (high f k) v)) (q:=bind (inject f k) (tail (high f k) v))
        (fun _ => rfl)).trans (back h le v))).guard v

def Fresh : Token → Prop
 | .keep (.ret (.source ..)) => False
 | _ => True

theorem fresh_pull (rank : Node → ℕ) (k i : ℕ) (xs : List Token) :
    ∀ x ∈ pull (active rank k) i xs, Fresh x := by
  induction xs generalizing i with
  | nil => simp [pull,Fresh]
  | cons x xs ih =>
    rw [pull]
    split
    · rename_i act
      refine List.forall_mem_cons.mpr ⟨trivial,List.forall_mem_cons.mpr ⟨?_,ih _⟩⟩
      cases x with
      | keep => contradiction
      | plain | cross => trivial
    · exact ih _

theorem local_call (h : Ordered f) (le : f.cut ≤ k) (ok : Fresh x) :
    EquivTree (bind (inject f k) (forestHigh (high f k) x)) (forestHigh f x) := by
  cases x with
  | keep e => rcases e with _|_|_|_|_|(_|_) <;> first | contradiction | intro;rfl
  | plain v | cross v =>
    change EquivTree (bind _ (highCall _ v)) (highCall _ v)
    by_cases upper : k ≤ f.rank v
    · have ok := le.trans upper
      rw [highCall,show (high f k).cut=k from rfl,show (high f k).rank=f.rank from rfl,ite_eq_left upper,highCall,ite_eq_left ok]
      exact bind_high h le v
    · rw [highCall,show (high f k).cut=k from rfl,show (high f k).rank=f.rank from rfl,ite_eq_right upper,bind]
      exact inject_seed f k v

theorem uncompressed (h : Ordered f) (le : f.cut ≤ k)
    (ok : ∀ x ∈ xs, Fresh x) (m : Seen) :
    (scan (forest (inject f k) (scan (forest (forestHigh (high f k)) xs) m).1) m).1 =
      (scan (forest (forestHigh f) xs) m).1 := by
  rw [factor_start (split_many f k xs),bind_many]
  exact congrArg Prod.fst (equiv_many _ _ xs (fun x hx => local_call h le (ok _ hx)) m)

end WMI.Search.Nested

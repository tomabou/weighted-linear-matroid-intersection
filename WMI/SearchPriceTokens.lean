import WMI.SearchPriceRows

/-! Non-numerical tape mass. A source or target may be inherited once
or introduced by a delayed mate. Paid active discoveries cannot
create more than a constant number of tape words per fresh vertex. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Recursive WMI.Search.RouteRAM
variable {V : Seen} {f : Frozen} {top : ℕ} {v : Node} {c d : ℕ}
variable {P Q : Skeleton} {φ : Packet → Bool}

def window (V : Seen) (f : Frozen) (top : ℕ) :=
  V.filter (fun v => decide (f.cut≤f.rank v ∧ f.rank v<top))

def Ticks (U : Seen) (φ : Packet → Bool) (P : Skeleton) (c : ℕ) :=
  ∀ m, (scan P m).1.countP φ + 4*free U (scan P m).2 ≤ 4*free U m+c

theorem Ticks.seq {U : Seen} (p : Ticks U φ P c) (q : Ticks U φ Q d) :
    Ticks U φ (.seq P Q) (c+d) := by
  intro m
  have A := p m
  have B := q (scan P m).2
  simp only [scan.eq_4,List.countP_append]
  omega

private theorem free_mono (U : Seen) (m : Seen) (v : Node) : free U (v::m) ≤ free U m := by
  unfold free
  apply filter_length_mono
  intro x
  simp only [decide_eq_true_eq,List.mem_cons,not_or]
  exact And.right

theorem Ticks.emit (U : Seen) (φ : Packet → Bool) (a : Packet) :
    Ticks U φ (.emit a) ((φ a).toNat) := by
  intro m
  cases H : φ a <;> simp [scan,H,Nat.add_comm]

theorem Ticks.guard {U : Seen} (p : Ticks U φ P c)
    (credit : c=0 ∨ (c≤4 ∧ v∈U)) : Ticks U φ (.guard v P) 0 := by
  intro m
  rw [scan]
  split
  · simp
  · rename_i fresh
    have A := p (v::m)
    rcases credit with rfl|⟨bound,mem⟩
    · have := free_mono U m v
      omega
    · have := free_decrease U m mem fresh
      omega

theorem Ticks.forest {α : Type} {U : Seen} (s : List α) (F : α → Skeleton)
    (fee : α → ℕ) (ok : ∀ a ∈ s, Ticks U φ (F a) (fee a)) :
    Ticks U φ (Search.forest F s) (s.map fee).sum := by
  induction s with
  | nil => intro m; change 0+4*free U m≤4*free U m+0; omega
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    exact a.seq (ih b)

theorem Ticks.zero_forest {α : Type} {U : Seen} (s : List α) (F : α → Skeleton)
    (ok : ∀ a ∈ s, Ticks U φ (F a) 0) : Ticks U φ (Search.forest F s) 0 := by
  have P := Ticks.forest s F (fun _ => 0) ok
  have eq : (s.map (fun _ => (0:ℕ))).sum=0 := by induction s <;> simp_all
  rwa [eq] at P

theorem high_ticks (closed : Closed f V) (mem : v∈V)
    (lower : f.cut≤f.rank v) (upper : f.rank v<top) :
    Ticks (window V f top) φ (highTree f.dag v) 0 := by
  induction v using highTree.induct f.dag with
  | case1 v ih =>
    rw [highTree.eq_1]
    let U := window V f top
    have sons : Ticks U φ
        (forest (fun w : {w // w∈f.dag.highChildren v} => highTree f.dag w.val)
          (f.dag.highChildren v).attach) 0 :=
      Ticks.zero_forest _ _ (fun w _ => ih w (closed _ _ (adjacent w.property))
        (Nested.children w.property) ((f.dag.hDecrease _ _ w.property).trans upper))
    let head := opening (fun i t => (f.dag.highMate i t).isSome) v
    have H := Ticks.forest head (fun e => Tree.emit (.frame e)) (fun e => (φ (.frame e)).toNat)
      (fun e _ => Ticks.emit U φ (.frame e))
    have M := Ticks.forest (f.dag.queries v) Tree.emit (fun q => (φ q).toNat)
      (fun q _ => Ticks.emit U φ q)
    have F := Ticks.emit U φ (.frame (.ret v))
    have bound (ls : List Packet) : (ls.map (fun a => (φ a).toNat)).sum ≤ ls.length := by
      induction ls with
      | nil => simp
      | cons a ls ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        cases φ a <;> simp at * <;> omega
    have B := bound (head.map Packet.frame)
    rw [List.map_map,List.length_map] at B
    change (head.map (fun e => (φ (.frame e)).toNat)).sum≤head.length at B
    have C := bound (f.dag.queries v)
    have bound' : head.length+(f.dag.queries v).length+1≤4 := by
      cases v with
      | source => simp [head,opening,Graph.queries]
      | target i g =>
        simp only [head,opening,Graph.queries]
        split <;> split <;> simp <;> split <;> simp
    refine (H.seq (sons.seq (M.seq F))).guard (.inr ⟨?_,?_⟩)
    · have lastBound : (φ (.frame (.ret v))).toNat≤1 := by cases φ (.frame (.ret v)) <;> decide
      omega
    · exact List.mem_filter.mpr ⟨mem, by simp [lower,upper]⟩

def seedPacket : Packet → Bool
  | .seed _ => true
  | _ => false

def own : Token → Bool
  | .keep _ => false
  | _ => true

def deferred (f : Frozen) (x : Token) := own x && !(active f.rank f.cut x)

private def tokenFee (φ : Packet → Bool) (f : Frozen) : Token → ℕ
  | .keep e => (φ (.frame e)).toNat
  | .plain v | .cross v => if f.cut≤f.rank v then 0 else (φ (.seed v)).toNat

theorem tape_ticks (closed : Closed f V) (xs : List Token)
    (mem : ∀ x∈xs, AllIn V x) (high : ∀ x∈xs, Atom.Limited f top x) (caps : Budget) :
    (Nested.result f xs caps).countP φ ≤ 4*(window V f top).length + (xs.map (tokenFee φ f)).sum := by
  have P : Ticks (window V f top) φ (forest (Atom.forestHigh f) xs) (xs.map (tokenFee φ f)).sum := by
    apply Ticks.forest
    intro x hx
    have inV := mem x hx
    have hi := high x hx
    cases x with
    | keep e => exact Ticks.emit _ _ _
    | plain v | cross v =>
      by_cases here : f.cut≤f.rank v
      · simpa only [Atom.forestHigh,tokenFee,Atom.highCall,ite_eq_left here] using
          high_ticks (φ:=φ) closed inV here hi
      · simpa only [Atom.forestHigh,tokenFee,Atom.highCall,ite_eq_right here] using
          Ticks.emit (window V f top) φ (.seed v)
  have B := P []
  have C := (Recursive.clip_sublist Packet.cost caps (scan (forest (Atom.forestHigh f) xs) []).1).countP_le (p:=φ)
  have D : free (window V f top) []=(window V f top).length := by simp [free]
  rw [D] at B
  exact C.trans (by omega)

theorem seeds_ticks (closed : Closed f V) (xs : List Token)
    (mem : ∀ x∈xs, AllIn V x) (high : ∀ x∈xs, Atom.Limited f top x) (caps : Budget) :
    (Nested.result f xs caps).countP seedPacket ≤ 4*(window V f top).length + xs.countP (deferred f) := by
  have H := tape_ticks (φ:=seedPacket) closed xs mem high caps
  suffices eq : (xs.map (tokenFee seedPacket f)).sum=xs.countP (deferred f) by rwa [eq] at H
  clear H mem high
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | keep e => simp [tokenFee,deferred,active,seedPacket,own,ih,Bool.toNat]
    | plain v | cross v =>
      by_cases T : f.cut ≤ f.rank v
      · simp [tokenFee,deferred,active,own,ih,T]
      · simp [tokenFee,deferred,active,seedPacket,own,ih,Bool.toNat,T,Nat.add_comm]

theorem length_ticks (closed : Closed f V) (xs : List Token)
    (mem : ∀ x∈xs, AllIn V x) (high : ∀ x∈xs, Atom.Limited f top x) (caps : Budget) :
    (Nested.result f xs caps).length ≤ 4*(window V f top).length + xs.length := by
  have H := tape_ticks (φ:=fun _ => true) closed xs mem high caps
  simp only [List.countP_true] at H
  refine H.trans (Nat.add_le_add_left ?_ _)
  clear H mem high
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [tokenFee,Bool.toNat]
    all_goals (try split) <;> (try simp_all) <;> omega

end WMI.Search.Build

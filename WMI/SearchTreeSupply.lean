import WMI.SearchTreeInstall
import WMI.SearchStripeSlots

/-!
# The actual supply of bank-addressable vertices

The list here is not an argument to the command. It is a finite
certificate of the domains of all dynamic caller IDs throughout
recursive execution. In particular a retired left singleton never
needs a fabricated physical source row.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials WMI.Search.RouteRAM WMI.Search.Recursive
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {G : Grid b}
variable {f : Frozen} {V : Seen} {xs : List Token} {ys : List Packet}
variable {v : Node} {ss : List Seed} {caps : Budget}

variable {U top e : ℕ}
open WMI.GX WMI.GX.Net
variable {E K F₀ F₁ : Type} [Field K] {D₀ D₁ : Matrix (Fin r) E K}
variable {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable [DecidableEq E] [DecidableEq K] {lo : ℕ}

def supply (A : Priority.Stage c F₀ F₁) : Seen :=
  (List.finRange r).map (fun i => .source false (A.p.tag (A.state.b₀ i))) ++
  ((A.q.labels.filter (fun e => decide (¬matched A.state e))).map
    (fun e => .source true (A.p.tag (.inl e))) ++ A.q.graph.cols)

theorem in_supply {v : Node} : v∈supply A ↔
    (∃ i, v=.source false (A.p.tag (A.state.b₀ i))) ∨
    (∃ e, v=.source true (A.p.tag (.inl e)) ∧ ¬matched A.state e) ∨
    v∈A.q.graph.cols := by
  simp only [supply,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq,
    List.mem_finRange,true_and,A.q.hl]
  exact or_congr (exists_congr fun _ => eq_comm) (or_congr
    (exists_congr fun _ => by rw [and_comm];exact and_congr eq_comm Iff.rfl) Iff.rfl)

theorem target_only {v : Node} (mem : v∈A.q.graph.cols) :
    ∃ i z, v=.target i (A.p.tag z) := by
  change v∈A.p.columns A.state A.q.labels at mem
  rw [Priority.columns,List.mem_mergeSort,List.mem_dedup,List.mem_append] at mem
  rcases mem with l|r
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp l;exact ⟨_,_,rfl⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp r;exact ⟨_,_,rfl⟩

theorem caller_of_supply {i : Bool} {a : ℕ} (mem : Node.source i a∈supply A) :
    Stripe.Caller A i (.source i a) := by
  rcases in_supply.mp mem with ⟨j,h⟩|⟨e,h,p⟩|inCols
  · cases i
    · exact ⟨j,h⟩
    · cases h
  · cases i
    · cases h
    · exact ⟨e,h,p⟩
  · obtain ⟨z,g,he⟩ := target_only inCols;cases he

theorem Work.callers (live : Work (supply A) caps U ys) (i : Bool) :
    ∀ v∈Dual.inputs i ys, Stripe.Caller A i v := by
  intro x hx
  obtain ⟨mem,l,rfl⟩ := live.sources i x hx
  exact caller_of_supply mem

theorem closed_supply (A : Priority.Stage c F₀ F₁) : Closed A.q.graph (supply A) := by
  intro u v edge
  obtain ⟨a,arc,_,_,rfl⟩ := (Priority.adj_iff A.q.hp A.q.ht A.q.hl A.q.mask A.q.cut).mp edge
  apply in_supply.mpr
  cases arc with
  | back e matched' =>
    left
    obtain ⟨i,hi⟩ := matched'
    exact ⟨i,by rw [←A.p.basic_left,hi];rfl⟩
  | forward e free =>
    right;left
    exact ⟨e,by simp [Net.forward,Priority.node,free],free⟩
  | left e i free _ =>
    right;right
    change A.p.node A.state (false,.inl e)∈_
    rw [Priority.node,ite_eq_right free]
    exact A.p.col_left _ A.q.hl _
  | right e i _ _ =>
    right;right
    change A.p.node A.state (true,A.state.b₁ i)∈_
    rw [A.p.basic_right]
    exact A.p.col_right _ _ _

theorem active_supply (A : Priority.Stage c F₀ F₁) (lo : ℕ) :
    ∀ x∈A.q.active lo, Stack.forget x.2∈supply A := by
  intro x hx
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hx
  rw [Priority.Sheet.seedAt] at hi
  cases he : A.state.b₀ i with
  | inl e => rw [he] at hi;cases hi
  | inr k =>
    rw [he] at hi
    cases hi
    apply in_supply.mpr
    left;refine ⟨i,?_⟩
    rw [he]
    simp [Frozen.part,Stack.forget]
    split <;> rfl

theorem addressable {v : Node} (mem : v∈supply A) :
    ∃ z, Parser.label v=A.p.tag z := by
  rcases in_supply.mp mem with ⟨i,rfl⟩|⟨e,rfl,_⟩|hv
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · obtain ⟨i,z,rfl⟩ := target_only hv;exact ⟨_,rfl⟩

theorem rank_high {v : Node} (mem : v∈supply A) :
    A.q.graph.rank v≤2*A.q.top+1 := by
  obtain ⟨z,hz⟩ := addressable mem
  change A.p.rank v≤_
  cases v with
  | source i a | target i a =>
    have := A.bound i z
    change a=A.p.tag z at hz
    rw [hz,Priority.rank];omega

theorem columns_bound (A : Priority.Stage c F₀ F₁) :
    A.q.graph.cols.length≤A.q.labels.length+r := by
  change (A.p.columns A.state A.q.labels).length≤_
  rw [Priority.columns,List.length_mergeSort]
  exact (List.dedup_sublist _).length_le.trans (by simp)

theorem supply_bound (A : Priority.Stage c F₀ F₁) :
    (supply A).length≤2*(A.q.labels.length+r) := by
  have len := columns_bound A
  simp only [supply,List.length_append,List.length_map,List.length_finRange]
  have lim := List.length_filter_le (fun e => decide (¬matched A.state e)) A.q.labels
  omega

theorem supply_valid (A : Priority.Stage c F₀ F₁) (lo : ℕ)
    (top : 2*A.q.top+1<G.cut (2^G.height)) (zero : G.cut 0=0)
    (limit : (32*(A.q.labels.length+r)+1)*2^G.height≤U) :
    Supply G (supply A) A.q.graph (A.q.active lo) U := by
  refine ⟨closed_supply A,active_supply A lo,fun _ h => (rank_high h).trans_lt top,?_,zero⟩
  have a := columns_bound A
  have b := supply_bound A
  have c := A.q.active_bound lo
  exact (Nat.mul_le_mul_right _ (show 2*(A.q.active lo).length+escrow A.q.graph (supply A)≤
    32*(A.q.labels.length+r)+1 by unfold escrow;omega)).trans limit

end WMI.Search.Build

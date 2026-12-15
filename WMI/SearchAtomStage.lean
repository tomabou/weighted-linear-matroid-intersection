import WMI.SearchAtomFeed

/-! # Atomic cut from SeedRAM through the packed crossing to the actual parser tape -/
namespace WMI.Search.Atom
open WMI.RAM

def trial (load : Cmd) := Cmd.seq launch (.seq load siblings)

theorem launch_ports {b k : ℕ} {s t : State b}
    (run : Exec launch s k t) (j : Reg) (hi : 34 ≤ j.val) : t.reg j = s.reg j := by
  have ne (i : Reg) (low : i.val < 34) : j ≠ i := by rintro rfl;omega
  cases run with
  | seq prep run =>
    cases run with
    | seq start post =>
      have before := PivotCache.Move.Preserves.value (z:=j) prep (ne _ (by decide))
      have after := preserve_boot start j (by omega)
      refine (PivotCache.Move.Preserves.value post ?_).trans (after.trans before)
      simp only [Trim.code,Trim.init,Trim.loop,Trim.step,Trim.read,Trim.pass,
        Trim.take,Trim.reject,block,PivotCache.Move.Preserves]
      repeat' first | constructor | exact ne _ (by decide)

structure Panel (b : ℕ) where
  cols : Splice.Slots b
  lower : Job
  base : ℕ
  mask : ℕ
  lanes : ℕ
  table : ℕ
  out : ℕ
  dest : ℕ
  shift : ℕ
  fields : ℕ
  stride : ℕ
  flags : ℕ

def Panel.overhead {b : ℕ} (P : Panel b) (w n packets : ℕ) :=
  Splice.cost b P.shift n P.cols.k w packets+214*(packets+P.cols.k*b)+18

end WMI.Search.Atom

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Atom WMI.RAM
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : Stage c F₀ F₁} {lo b base keys p d : ℕ} {s : State b} {J : Atom.Job} {caps : Budget}

open WMI.GX.Net.Lane
variable {P : Panel b} {codec : Packed.Codec K} {load : Cmd} {fee : ℕ → ℕ → ℕ}
variable {xs : List Packet}

theorem live_classified (A : Stage c F₀ F₁) (lo : ℕ) :
    SplitRoots A.q.graph (A.q.active lo) := by
  intro x hx v hv
  obtain ⟨i,_,he⟩ := List.mem_filterMap.mp hx
  unfold Sheet.seedAt at he
  split at he
  · cases he
    simp only [Frozen.part] at hv
    split at hv
    · contradiction
    · rename_i low
      cases hv
      exact Nat.lt_of_not_ge low
  · contradiction

def Caller (A : Stage c F₀ F₁) (lo : ℕ) (v : Node) : Prop :=
  ∃ i j : Fin r, lo ≤ i.val ∧ A.state.b₀ i = .inr j ∧
    v = .source false (A.p.tag (.inr j))

def Typed (A : Stage c F₀ F₁) (lo : ℕ) : Packet → Prop
  | .frame _ => True
  | .row v | .seed v => A.Caller lo v

theorem roots_typed (A : Stage c F₀ F₁) (lo : ℕ)
    (ss : List Seed) (sub : ss ⊆ A.q.active lo)
    (m : Seen) (x : Packet) (hx : x ∈ (scan (forest seedTree ss) m).1) :
    A.Typed lo x := by
  induction ss generalizing m with
  | nil => contradiction
  | cons a as ih =>
    rw [forest,scan.eq_4,List.mem_append] at hx
    rcases hx with own|tail
    · obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp (sub (List.mem_cons_self ..))
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hi
      unfold Sheet.seedAt at he
      split at he
      · rename_i j basis
        cases he
        have ok : A.Caller lo (.source false (A.p.tag (.inr j))) :=
          ⟨_,j,Nat.le_add_right _ _,basis,rfl⟩
        simp only [seedTree,seedMode,Frozen.part] at own
        split at own
        · by_cases seen : Node.source false (A.p.tag (.inr j)) ∈ m
          · simp [template,source,scan,Stack.forget,Parser.label,seen] at own
            subst x;trivial
          · simp [template,source,scan,Stack.forget,Parser.label,seen] at own
            rcases own with rfl|rfl|rfl|rfl <;> first | exact ok | trivial
        · simp [template,scan,Stack.forget,Parser.label] at own
          rcases own with rfl|rfl <;> first | exact ok | trivial
      · contradiction
    · exact ih (fun _ h => sub (List.mem_cons_of_mem _ h)) _ tail

theorem typed_callers (h : A.AtomicRoots lo)
    (x : Packet) (hx : x ∈ A.splitCalls caps lo) : A.Typed lo x := by
  rw [splitCalls,walk_eq,List.map_id] at hx
  have mem := (Recursive.clip_sublist Packet.cost caps _).subset hx
  rw [← seed_forest (roots_quiet h)] at mem
  exact A.roots_typed lo _ (List.Subset.refl _) _ x mem

structure Operands (A : Stage c F₀ F₁) (codec : Packed.Codec K) (P : Panel b)
    (s : State b) (caps : Budget) (xs : List Packet) : Prop where
  work : Splice.Work P.cols s P.mask P.lanes P.table P.base P.out xs
  filters : Cross.Filter.Inputs s P.mask (Mask.queries xs).length P.cols.k
    P.lanes P.shift P.fields P.flags P.stride (planes r)
  holes : Splice.Padding P.cols s (Mask.queries xs).length P.flags (planes r)
  reserved : Reserve P.lower s A.q.graph P.cols P.mask P.out P.dest caps xs
  cells : ∀ x ∈ P.cols.cols, ∀ j, ∀ hj : j < (Mask.queries xs).length,
      let pos := P.cols.chunk x*(Mask.queries xs).length+j
      Cell A codec s (P.fields+pos*P.stride) (P.flags+pos*(1+2*planes r))
        (P.cols.lane x) (Mask.queries xs)[j] x

/-- A loader has to work for every permitted request tape, not only
one search outcome. It cannot supply a support bit for a compatible
live cell: the value and both independent prices are required. -/
def Loader (A : Stage c F₀ F₁) (codec : Packed.Codec K) (P : Panel b)
    (s : State b) (lo z : ℕ) (caps : Budget) (load : Cmd) (fee : ℕ → ℕ → ℕ) :=
  ∀ v : State b, ∀ xs : List Packet,
    (∀ i : Reg, 34 ≤ i.val → v.reg i=s.reg i) →
    (∀ u : Word b, u.val < z → v.mem u=s.mem u) →
    Prepared v P.base xs → xs.length ≤ 4*(r-lo) →
    (∀ a ∈ xs, A.Typed lo a) →
    (∀ i, xs.countP (rowSide i) ≤ caps i) →
    ∃ u cpu, Exec load v cpu u ∧ cpu ≤ fee xs.length (Mask.queries xs).length ∧
      A.Operands codec P u caps xs

theorem two_atoms (h : A.AtomicRoots lo) (low : SilentBelow A.q.graph)
    (boot : Atom.Boot J s p P.base (A.q.active lo)) (limit : BudgetInput s caps)
    (order : P.cols.cols=A.q.graph.dag.columns)
    (loader : A.Loader codec P s lo J.z caps load fee)
    (text : (trial load).span < 2^b) :
    let n := (A.splitRows caps lo).length
    let m := (A.splitCalls caps lo).length
    ∃ t cpu, run (compile (trial load)) cpu (word b 0) s = some t ∧
      cpu ≤ 148*(r-lo)+14+fee m n+P.overhead (planes r) n m ∧
      Concludes t P.dest (epoch caps A.q.graph.dag (A.q.active lo) [] []) := by
  intro n m
  obtain ⟨v,k,start,initial,ready,size,price,frame⟩ := Atom.first boot (roots_quiet h) limit
  have len := A.q.active_bound lo
  have small : m ≤ 4*(r-lo) := by
    change m ≤ 4*(A.q.active lo).length at size
    omega
  obtain ⟨u,j,mat,hj,image⟩ := loader v (A.splitCalls caps lo)
    (launch_ports start) frame ready small (typed_callers h) price
  have fit : Splice.command.span < 2^b := by
    simp only [trial,siblings,Cmd.span] at text;omega
  obtain ⟨t,w,go,le,bound,last,_⟩ := siblings_exec image.work fit image.filters image.holes
    (f:=A.q.graph) (fun x hx i hi => (image.cells x hx i hi).exact
      (List.mem_filter.mp (show x ∈ A.q.graph.dag.columns by rwa [←order])).1)
    image.reserved order low (high_legal (live_classified A lo))
  have run : Exec (trial load) s (k+(j+w)) t := .seq start (.seq mat go)
  refine ⟨t,_,run.run_compile text,?_,last⟩
  change k ≤ 64*(A.q.active lo).length+21*m+13 at initial
  change j ≤ fee m n at hj
  change w ≤ Splice.cost b P.shift n P.cols.k (planes r) m+214*_+18 at le
  change _ ≤ m+P.cols.k*b at bound
  unfold Panel.overhead
  omega

end WMI.GX.Net.Priority.Stage

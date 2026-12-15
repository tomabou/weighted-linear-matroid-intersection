import WMI.SearchTrimLoop

/-! # Compiled upper production from the live basis suffix, with caps -/
namespace WMI.Search.Atom
open WMI.RAM WMI.Search.Cross WMI.Search.Splice

variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}

variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}

open Cut
variable {f : Frozen} {top : ℕ} {i : Bool} {seed : Seed} {ss : List Seed}


def openRoots (f : Frozen) (ss : List Seed) :=
  ∀ a ∈ ss, ∃ g, Stack.forget a.2 = .source false g ∧
    (a.2 = .inl (.source false g) → f.dag.highRow false g = [])

theorem seed_forest (h : openRoots f ss) (m : Seen) :
    scan (forest seedTree ss) m = scan (forest (seedPlan f.dag) ss) m := by
  induction ss generalizing m with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨g,src,empty⟩ := h _ (List.mem_cons_self ..)
    have next : scan (seedTree x) m = scan (seedPlan f.dag x) m := by
      rcases x with ⟨serial,v|v⟩
      · change v = _ at src
        subst v
        have no : f.dag.highChildren (.source false g) = [] := by
          rw [Graph.highChildren,empty rfl];rfl
        simp only [seedTree,seedPlan,seedMode,Stack.forget,Sum.elim,Sum.isRight,
          Bool.false_eq_true,ite_false,id_eq,Parser.label,template]
        rw [highTree.eq_1,nodes]
        simp [no,opening,Graph.queries,forest,scan,source]
      · change v = _ at src;subst v;rfl
    rw [forest,forest,scan.eq_4,scan.eq_4,next,ih
      (fun a ha => h a (List.mem_cons_of_mem _ ha))]

def launch := Cmd.seq (.op (.mov 20 2))
  (.seq boot (.seq (.op (.mov 21 3)) Trim.code))

theorem preserve_boot {k : ℕ} (run : Exec boot s k t) (j : Reg) (hi : 12 ≤ j.val) :
    t.reg j=s.reg j := by
  have ne (i : Reg) (low : i.val < 12) : j ≠ i := by rintro rfl;omega
  apply PivotCache.Move.Preserves.value run
  simp only [boot,bootLoop,bootStep,pass,grab,template,source,compileTree,ite_true,
    guard,emit,test,block,PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

structure BudgetInput (s : State b) (caps : Budget) : Prop where
  left : s.reg 22=word b (caps false)
  right : s.reg 23=word b (caps true)
  width : ∀ i, caps i < 2^b

variable {caps : Budget}

def Prepared (t : State b) (d : ℕ) (xs : List Packet) :=
  Lanes.Written t d (words request xs) ∧
  (t.reg 24).val=xs.length ∧ (t.reg 28).val=(Mask.queries xs).length

theorem first (h : Boot J s p d ss) (roots : openRoots f ss)
    (limit : BudgetInput s caps) :
    let xs := highStream f.dag ss [] caps
    ∃ t k, Exec launch s k t ∧ k ≤ 64*ss.length+21*xs.length+13 ∧
      Prepared t d xs ∧ xs.length ≤ 4*ss.length ∧
      (∀ i, xs.countP (rowSide i) ≤ caps i) ∧
      (∀ z : Word b, z.val < J.z → t.mem z=s.mem z) := by
  let u := (Op.mov 20 2).exec s
  have gap := h.gap
  have fit := h.fit
  have data := seed_frame (t:=u) (J:=J) h.data (by omega) h.room (fun _ _ => rfl)
  have input : Boot J u p d ss :=
    ⟨h.cursor,h.left,h.dest,h.marks,h.fresh,data,h.small,h.room,h.gap,h.fit,h.widthOK⟩
  obtain ⟨v,j,go,price,out,cnt,_⟩ := generate input
  have bound := boot_length ss []
  let y := (Op.mov 21 3).exec v
  have trim : Trim.Args y d caps (scan (forest seedTree ss) []).1 := by
    refine ⟨?_,?_,?_,?_,by have := h.widthOK;omega,limit.width,
      written_same (s:=v) rfl out.1,by omega⟩
    · exact (preserve_boot go 20 (by decide)).trans h.dest
    · change v.reg 3 = _
      rw [←cnt,word_round]
    · exact (preserve_boot go 22 (by decide)).trans limit.left
    · exact (preserve_boot go 23 (by decide)).trans limit.right
  obtain ⟨t,k,ex,cost,done⟩ := Trim.exec trim
  have tape : highStream f.dag ss [] caps =
      clip Packet.cost caps (scan (forest seedTree ss) []).1 := by
    rw [highStream,walk_eq,List.map_id,seed_forest roots]
    rfl
  intro xs
  have sz := (Recursive.clip_sublist Packet.cost caps (scan (forest seedTree ss) []).1).length_le
  refine ⟨t,_,.seq .op (.seq go (.seq .op ex)),?_,?_,?_,fun i => query_budget i _ _ _ _,?_⟩
  · unfold xs;rw [tape];omega
  · unfold xs;rw [tape];exact ⟨done.tape,done.count,done.callers⟩
  · unfold xs;rw [tape];omega
  · intro z hz
    exact (congrFun done.mem z).trans (out.prior gap z hz)

end WMI.Search.Atom

namespace WMI.GX.Net.Priority.Stage
open WMI.Search WMI.Search.Cut WMI.Search.Atom WMI.RAM
variable {E K F₀ F₁ : Type} [Field K] {r : ℕ}
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁}
variable [DecidableEq E] [DecidableEq K]
variable {A : Stage c F₀ F₁} {lo b base keys p d : ℕ} {s : State b} {J : Atom.Job} {caps : Budget}

/-- Cut chosen immediately below the root interval. No condition on
the lower rows, masks or existence of an augmentation is required. -/
def AtomicRoots (A : Stage c F₀ F₁) (lo : ℕ) :=
  ∀ i j : Fin r, lo ≤ i.val → A.state.b₀ i = .inr j →
    A.q.cut ≤ A.p.rank (.source false (A.p.tag (.inr j))) →
    A.q.graph.dag.highRow false (A.p.tag (.inr j)) = []

theorem roots_quiet (h : A.AtomicRoots lo) : openRoots A.q.graph (A.q.active lo) := by
  intro x hx
  obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hx
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hi
  unfold Sheet.seedAt at he
  split at he
  · rename_i j basis
    cases he
    refine ⟨A.p.tag (.inr j),?_,?_⟩
    · simp only [Frozen.part];split <;> rfl
    · simp only [Frozen.part]
      split
      · rename_i cut
        exact fun _ => h _ _ (Nat.le_add_right _ _) basis cut
      · simp
  · contradiction

theorem generated_rows (h : A.AtomicRoots lo)
    (boot : Atom.Boot J s p d (A.q.active lo))
    (limit : Atom.BudgetInput s caps) (text : Atom.launch.span < 2^b) :
    ∃ t k, run (compile Atom.launch) k (word b 0) s = some t ∧
      k ≤ 148*(r-lo)+14 ∧
      Lanes.Written t d (Splice.words Splice.request (A.splitCalls caps lo)) ∧
      (t.reg 24).val = (A.splitCalls caps lo).length ∧
      (t.reg 28).val = (A.splitRows caps lo).length ∧
      (∀ i, (A.splitCalls caps lo).countP (rowSide i) ≤ caps i) ∧
      (∀ z : Word b, z.val < J.z → t.mem z=s.mem z) := by
  obtain ⟨t,k,go,cost,⟨tape,len,cnt⟩,size,queries,fr⟩ := Atom.first boot (roots_quiet h) limit
  have := A.q.active_bound lo
  exact ⟨t,_,go.run_compile text,by omega,tape,len,cnt,queries,fr⟩

end WMI.GX.Net.Priority.Stage

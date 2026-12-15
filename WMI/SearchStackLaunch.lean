import WMI.SearchStackMoves

/-!
# Launch controller on event records

The controller branches on the outcome of the actual parser, not on
a supplied success bit. Failure resets the cursor. Success overwrites
the label stack with physical pairs and stages the first numerical move.
-/
namespace WMI.Search.Parser
open WMI.RAM WMI.GX

variable {b r n u h l k a d : ℕ} {s t : State b}
variable {F₀ F₁ : Type} {B₀ B₁ : Fin r → ℕ} {G₀ : F₀ → ℕ} {G₁ : F₁ → ℕ}
variable {σ₀ : F₀ ≃ Fin n} {σ₁ : F₁ ≃ Fin n}
variable {ms : List (Table.Move (Fin r) F₀)} {ns : List (Table.Move F₁ (Fin r))}
variable {vs : Seen} {es : List Event}

def Line (s : State b) : ℕ → Seen → Prop
  | _,[] => True
  | u,v::vs => s.mem (word b u) = word b (label v) ∧ Line s (u+1) vs

theorem Line.append {v : Node} (hl : Line s u vs)
    (ht : s.mem (word b (u+vs.length)) = word b (label v)) :
    Line s u (vs ++ [v]) := by
  induction vs generalizing u with
  | nil => exact ⟨ht,trivial⟩
  | cons x xs ih =>
    rw [List.length_cons,show u+(xs.length+1)=u+1+xs.length by omega] at ht
    exact ⟨hl.1,ih hl.2 ht⟩

theorem StackAt.forward (h : StackAt s u vs) : Line s u vs.reverse := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    rw [List.reverse_cons]
    apply (ih h.2).append
    rw [List.length_reverse]
    exact h.1

def command := Cmd.seq code (.branch 170 (.op (.lit 141 0)) launch)

theorem exhausted (inp : Input s d u es) (hist : Stack.read [] es = .active []) :
    ∃ t k, Exec command s k t ∧ k ≤ 17*es.length+10 ∧ Frame s t u es.length ∧
      t.reg 170 = word b 1 ∧ t.reg 141 = word b 0 := by
  obtain ⟨t,k,he,hk,out,fr⟩ := execution inp (by rw [hist];simp)
  rw [hist] at out
  have one := inp.width
  have test : t.reg 170 ≠ word b 0 := by
    intro eq
    have hh := congrArg Fin.val (out.1.symm.trans eq)
    rw [word_exact (by omega),word_val,Nat.zero_mod] at hh
    contradiction
  exact ⟨_,_,.seq he (.yes test .op),by omega,fr,out.1,rfl⟩

theorem run_block {ops : List Op} (run : Exec (block ops) s k t) : t = execute ops s := by
  induction ops generalizing k s with
  | nil => cases run; rfl
  | cons o ops ih =>
    cases run with
    | seq first second =>
      cases first
      exact ih second

theorem success {x : Table.Move (Fin r) F₀} {y : Table.Move F₁ (Fin r)}
    (inp : Input s d u es) (hist : Stack.read [] es = .won vs)
    (L : Bank s l u B₀ G₀ σ₀) (R : Bank s h u B₁ G₁ σ₁)
    (path : ∀ v : State b, Line v u vs.reverse → Tags v B₀ B₁ G₀ G₁ u (x::ms) (y::ns))
    (len : vs.length = 4*(x::ms).length)
    (labels : s.reg 100 = word b a) (rows : s.reg 102 = word b r)
    (left : s.reg 178 = word b l) (right : s.reg 179 = word b h) :
    ∃ t k, Exec command s k t ∧ k ≤ 24*es.length+16 ∧ Frame s t u es.length ∧
      t.reg 170 = word b 0 ∧ (t.reg 165).val = 4*(x::ms).length ∧
      Queue t σ₀ σ₁ u (x::ms) (y::ns) ∧ PivotCache.Labels.Args t a l x.g (σ₀ x.h) ∧
      (t.reg 141).val = x.g.val+1 := by
  obtain ⟨v,k,he,hk,out,fr⟩ := execution inp (by rw [hist];simp)
  rw [hist] at out
  obtain ⟨test,depth,cap,data⟩ := out
  rw [len] at depth cap
  have high := inp.high
  have L' := L.shift (by omega) (fun z hz => fr z (.inl hz)) le_rfl
  have R' := R.shift (by omega) (fun z hz => fr z (.inl hz)) le_rfl
  have one : v.reg 166 = word b 1 := by
    unfold code at he
    cases he with
    | seq a run =>
      have hg : PivotCache.Move.Preserves (.loop 164 (block step)) 166 := by decide
      rw [PivotCache.Move.Preserves.value run hg]
      rw [run_block a];rfl
  obtain ⟨t,run,hq,hf,args,cursor⟩ := launch_queue L' R' (path _ data.forward) (by omega)
    ((preserved he 100 (by decide)).trans labels)
    ((preserved he 102 (by decide)).trans rows)
    ((preserved he 163 (by decide)).trans inp.base) depth one
    ((preserved he 178 (by decide)).trans left)
    ((preserved he 179 (by decide)).trans right)
  refine ⟨t,_,.seq he (.no test run),by omega,?_,(launch_preserves run 170 (by decide)).trans test,
    ?_,hq,args,cursor⟩
  · intro z hz
    rw [hf z (by omega),fr z hz]
  · rw [launch_preserves run 165 (by decide),depth]

theorem read_exchanges {ps : List Stack.Exchange} (he : Stack.exchanges es = some ps) :
    Stack.read [] es = .won (Stack.back ps.reverse) := by
  have inv {xs : Seen} {ys : List Stack.Exchange} (h : Stack.parse xs = some ys) :
      xs = Stack.back ys := by
    induction xs using Stack.parse.induct generalizing ys with
    | case1 => simp [Stack.parse] at h;subst ys; rfl
    | case2 t j g rest ih =>
      rw [Stack.parse,ite_eq_left rfl] at h
      obtain ⟨more,parse,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ih parse];rfl
    | case3 i t j g rest hi => simp [Stack.parse,hi] at h
    | case4 xs hx hy => rw [Stack.parse.eq_3 _ hx hy] at h;contradiction
  unfold Stack.exchanges at he
  split at he <;> try contradiction
  obtain ⟨ps,hp,rfl⟩ := Option.map_eq_some_iff.mp he
  rwa [List.reverse_reverse,←inv hp]

theorem no_win {t : Seen} (hs : Stack.read vs es = .won t) :
    ∃ e ∈ es, cost e = .win := by
  induction es generalizing vs with
  | nil => contradiction
  | cons e es ih =>
    by_cases h : cost e = .win
    · exact ⟨e,List.mem_cons_self ..,h⟩
    · have tail : Stack.read (applyEvent vs e) es = .won t := by
        cases e <;> simp only [Stack.read,applyEvent] at hs ⊢ <;> first | exact hs | contradiction |
          (split at hs <;> first | contradiction | exact hs)
      obtain ⟨f,hf,hc⟩ := ih tail
      exact ⟨f,List.mem_cons_of_mem _ hf,hc⟩

theorem read_miss {g : DAG} {ss : List Seed}
    (miss : ¬∃ e ∈ answer (reference g ss [] []), cost e = .win) :
    Stack.read [] (answer (reference g ss [] [])) = .active [] := by
  have h := Stack.reference_stack g ss [] []
  unfold Stack.Good at h
  rw [← Stack.read_answer] at h
  exact h.resolve_right (fun ⟨_,hw,_⟩ => miss (no_win hw))

end WMI.Search.Parser


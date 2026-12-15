import WMI.SearchStackRAM

/-!
# Exact stack-parser loop and extraction of exchange labels

The same command handles exhaustion and success. It stops on the
first success, so even a longer chronological tape need not be scanned
past that marker. Correctness is required only on reachable tapes.
-/
namespace WMI.Search.Parser
open WMI.RAM

variable {b a u k n : ℕ} {s t : State b} {e : Event} {es : List Event} {vs : Seen}

def Done (t : State b) (u capacity : ℕ) (flag : ℕ) (vs : Seen) : Prop :=
  t.reg 170 = word b flag ∧ (t.reg 165).val = vs.length ∧
    vs.length ≤ capacity ∧ StackAt t u vs

def Out (t : State b) (u capacity : ℕ) : Stack.Result → Prop
  | .malformed => False
  | .active vs => Done t u capacity 1 vs
  | .won vs => Done t u capacity 0 vs

theorem Out.grow {x : Stack.Result} {m : ℕ}
    (h : Out s u k x) (le : k ≤ m) : Out s u m x := by
  cases x with
  | malformed => exact h
  | active | won => exact ⟨h.1,h.2.1,h.2.2.1.trans le,h.2.2.2⟩

theorem effect_le (vs : Seen) (e : Event) : (applyEvent vs e).length ≤ vs.length + 1 := by
  cases e <;> simp [applyEvent]
  omega

theorem scan (hw : 11 < 2^b) (g : Ready s a u vs.length es.length) (on : s.reg 170 = word b 1)
    (ht : Tape s a es) (hs : StackAt s u vs)
    (low : a+2*es.length ≤ u) (space : u+vs.length+es.length < 2^b)
    (valid : Stack.read vs es ≠ .malformed) :
    ∃ t k, Exec (.loop 164 (block step)) s k t ∧ k ≤ 17*es.length+1 ∧
      Out t u (vs.length + es.length) (Stack.read vs es) ∧ Frame s t u (vs.length+es.length) := by
  induction es generalizing a vs s with
  | nil =>
    exact ⟨s,1,.stop g.todo,by simp,
      ⟨on,by rw [g.depth,word_exact (by omega)],le_rfl,hs⟩,fun _ _ => rfl⟩
  | cons e es ih =>
    rw [List.length_cons] at low space g ⊢
    obtain ⟨gu,flag,su,fr⟩ := advance g hw ht hs space valid
    let w := execute step s
    have test : s.reg 164 ≠ word b 0 := by
      intro he
      have eq := congrArg Fin.val (g.todo.symm.trans he)
      rw [word_exact (by omega),word_val,Nat.zero_mod] at eq
      omega
    have skip (z : Word b) (hz : z.val < u ∨ u + (vs.length+(es.length+1)) ≤ z.val) :
        w.mem z = s.mem z := by
      apply fr
      rintro rfl
      rw [word_exact (by omega)] at hz
      omega
    have paid : step.length = 15 := rfl
    by_cases stop : more e = 0
    · have finish : Stack.read vs (e::es) = .won vs ∧ applyEvent vs e = vs := by
        cases e <;> simp [more] at stop
        simp only [Stack.read] at valid ⊢
        split at valid <;> first | contradiction | simp [*,applyEvent]
      rw [stop,Nat.mul_zero,finish.2] at gu
      rw [finish.1]
      refine ⟨w,_,.more test (block_exec _ _) (.stop gu.todo),by omega,
        ⟨?_,?_,by omega,hs.frame (by omega) ?_⟩,skip⟩
      · rw [stop] at flag;exact flag
      · rw [show w.reg 165 = word b vs.length from gu.depth,word_exact (by omega)]
      · intro z hz
        apply fr
        rintro rfl
        rw [word_exact (by omega)] at hz
        omega
    · have one : more e = 1 := by cases e <;> simp [more] at stop ⊢
      have eq : Stack.read vs (e::es) = Stack.read (applyEvent vs e) es := by
        cases e <;> simp only [Stack.read,applyEvent] at valid ⊢
        · contradiction
        · split at valid <;> first | contradiction | simp [*]
      rw [one,Nat.mul_one] at gu
      rw [one] at flag
      rw [eq] at valid ⊢
      have ne := effect_le vs e
      have keep (z : Word b) (hz : z.val < u) : w.mem z = s.mem z := skip z (.inl hz)
      have tape := Tape.frame (show Tape s (a+2) es from ht.2.2) keep (by omega) (by omega)
      obtain ⟨t,k,run,hk,out,frame⟩ := ih gu flag tape su (by omega) (by omega) valid
      refine ⟨t,_,.more test (block_exec _ _) run,by omega,out.grow (by omega),?_⟩
      intro z hz
      rw [frame z (by omega)]
      exact skip z hz

structure Input (s : State b) (a u : ℕ) (es : List Event) : Prop where
  tape : Tape s a es
  ptr : s.reg 162 = word b a
  base : s.reg 163 = word b u
  todo : s.reg 164 = word b es.length
  low : a+2*es.length ≤ u
  high : u+es.length < 2^b
  width : 11 < 2^b

theorem preserved (h : Exec code s k t) (z : Reg)
    (hz : z.val < 162 ∨ z.val = 163 ∨ 177 < z.val) : t.reg z = s.reg z := by
  apply WMI.PivotCache.Move.Preserves.value h
  have ne (j : Reg) (h : j.val = 162 ∨ 164 ≤ j.val ∧ j.val ≤ 177) : z ≠ j := by
    rintro rfl;omega
  simp only [code,init,step,block,WMI.PivotCache.Move.Preserves]
  repeat' first | constructor | exact ne _ (by decide)

theorem execution (h : Input s a u es) (valid : Stack.read [] es ≠ .malformed) :
    ∃ t k, Exec code s k t ∧ k ≤ 17*es.length+7 ∧ Out t u es.length (Stack.read [] es) ∧
       Frame s t u es.length := by
  have g : Ready (execute init s) a u 0 es.length :=
    ⟨h.ptr,h.base,h.todo,rfl,rfl,rfl,rfl,rfl⟩
  have ht := h.tape.frame (u:=u) (t:=execute init s) (fun _ _ => rfl) h.low
    (by have := h.high; omega)
  obtain ⟨t,k,run,hk,out,fr⟩ := scan (vs:=[]) h.width g rfl ht (by trivial) h.low h.high valid
  simp only [List.length_nil,Nat.zero_add] at out fr
  exact ⟨t,_,.seq (block_exec _ _) run,by change 6+k ≤ _;omega,out,fr⟩

def Pairs (s : State b) : ℕ → List Stack.Exchange → Prop
  | _,[] => True
  | u,(_,x,y)::ps => s.mem (word b u) = word b x ∧
      s.mem (word b (u+1)) = word b y ∧ Pairs s (u+2) ps

theorem back_length (ps : List Stack.Exchange) : (Stack.back ps).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,x,y⟩
    simp only [Stack.back,List.length_cons,ih]
    omega

theorem Pairs.append {ps : List Stack.Exchange} {i : Bool} {x y : ℕ} (hp : Pairs s u ps)
    (h₀ : s.mem (word b (u+2*ps.length)) = word b x)
    (h₁ : s.mem (word b (u+2*ps.length+1)) = word b y) :
    Pairs s u (ps ++ [(i,x,y)]) := by
  induction ps generalizing u with
  | nil => exact ⟨h₀,h₁,trivial⟩
  | cons p ps ih =>
    rcases p with ⟨side,a,b'⟩
    rw [List.length_cons,show u+2*(ps.length+1)=u+2+2*ps.length by omega] at h₀ h₁
    exact ⟨hp.1,hp.2.1,ih hp.2.2 h₀ h₁⟩

theorem from_stack {ps : List Stack.Exchange} (h : StackAt s u (Stack.back ps)) :
    Pairs s u ps.reverse := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨i,x,y⟩
    simp only [Stack.back,StackAt,List.length_cons,back_length,label] at h
    rw [List.reverse_cons]
    apply (ih h.2.2).append
    · rw [List.length_reverse];exact h.2.1
    · rw [List.length_reverse,Nat.add_assoc];exact h.1

theorem output {ps : List Stack.Exchange} (done : Done s u k 0 (Stack.back ps.reverse)) :
    s.reg 170 = word b 0 ∧ (s.reg 165).val = 2*ps.length ∧
      2*ps.length ≤ k ∧ Pairs s u ps := by
  obtain ⟨flag,count,small,stack⟩ := done
  rw [back_length,List.length_reverse] at count small
  have h := from_stack stack
  rw [List.reverse_reverse] at h
  exact ⟨flag,count,small,h⟩

end WMI.Search.Parser


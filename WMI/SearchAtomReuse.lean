import WMI.SearchAtomLoop

/-!
# Exactly which guards an atomic call may read

The initial marks outside the labels on this call tape are arbitrary,
including stale marks from previous scales. They are carried as a
suffix of the seen list and cannot affect the emitted packets.
-/
namespace WMI.Search.Atom.Reuse
open WMI.RAM WMI.Search.Cross WMI.Search.Splice
variable {b z n a p r d c g : ℕ} {s t y : State b} {m : Seen} {xs ys : List Packet}
variable {J : Job} {v : Node} {rows : Bool} {desc : Node → Mode} {ts : List Token}
variable {x : Token} {P : Skeleton}

def relevant (J : Job) (v : Node) (x : Token) :=
  12≤(tag x).1 ∧ Parser.label v=(tag x).2 ∧ Parser.label v<J.n

def fresh (J : Job) (s : State b) (ts : List Token) :=
  ∀ v, ∀ x∈ts, relevant J v x → s.mem (word b (index J v))=word b 0

def stale (J : Job) (s : State b) :=
  ((List.range J.n).flatMap fun g =>
    [Node.source false g,.source true g,.target false g,.target true g]).filter
      fun v => decide (s.mem (word b (index J v))≠word b 0)

theorem marks (J : Job) (s : State b) : Marks J s (stale J s) := by
  intro v hv
  have own : v∈(List.range J.n).flatMap (fun g =>
      [Node.source false g,.source true g,.target false g,.target true g]) := by
    refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hv,?_⟩
    rcases v with ⟨_|_,_⟩|⟨_|_,_⟩ <;> simp [Parser.label]
  simp only [stale,List.mem_filter,own,true_and,decide_eq_true_eq,not_not]

def avoids (m : Seen) : Skeleton → Prop
  | .guard v p => v∉m ∧ avoids m p
  | .seq p q => avoids m p ∧ avoids m q
  | _ => True

theorem suffix (ok : avoids m P) (other : Seen) :
    scan P (other++m)=((scan P other).1,(scan P other).2++m) := by
  induction P generalizing other with
  | nil | emit => rfl
  | guard v p ih =>
    rw [avoids] at ok
    simp only [scan,List.mem_append,ok.1,or_false]
    split
    · rfl
    · exact ih ok.2 (v::other)
  | seq p q ih ij =>
    simp only [scan,ih ok.1,ij ok.2]

theorem local_safe (safe : ∀ v, Parser.label v=g → v∉m) (hp : Local g P) :
    avoids m P := by
  induction P with
  | nil | emit => trivial
  | guard v p ih => exact ⟨safe v hp.1,ih hp.2⟩
  | seq p q ih ij => exact ⟨ih hp.1,ij hp.2⟩

theorem same (inp : Input J s p d desc ts) (cleared : fresh J s ts) :
    (discover rows desc ts (stale J s)).1=(discover rows desc ts []).1 := by
  have safe (x : Token) (hx : x∈ts) : avoids (stale J s) (term rows desc x) := by
    have key := inp.headers x hx
    cases x with
    | keep => trivial
    | plain v | cross v =>
      apply local_safe _ (template_ok _ _ _).1
      intro u eq
      have low : Parser.label u < J.n := eq.trans_lt key.1
      exact (marks J s u low).mp (cleared u _ hx ⟨by simp [tag] <;> omega,eq,low⟩)
  have ok : avoids (stale J s) (forest (term rows desc) ts) := by
    clear inp cleared
    induction ts with
    | nil => trivial
    | cons x xs ih =>
      obtain ⟨fr,bk⟩ := List.forall_mem_cons.mp safe
      exact ⟨fr,ih bk⟩
  have h := congrArg Prod.fst (suffix ok [])
  exact h

end WMI.Search.Atom.Reuse

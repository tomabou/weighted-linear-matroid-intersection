import WMI.SearchTrialRecord

/-!
# Arithmetic DFS geometry, with no recursion stack

A padded complete tree with 2^h leaves occupies S(h)=6·2^h−5
eight-word records. Each command gets one workspace stride. Thus on
return from either child the original parent cursor is recovered by
subtracting (S(h)+1)·stride from the current cursor. Whether it was
the high child is determined by a single bit of the dyadic origin.
The rank and panel directories need one entry per leaf, not per
vertex of the implicit exchange graph.
-/
namespace WMI.Search.Build
open WMI.RAM WMI.Search.Cut WMI.Search.Nested WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Trials
variable {b r n h i j k l a p q d m pc z : ℕ} {s t u : State b} {g : Frozen}
variable {left right : Cmd} {shield' : Reg → Prop}

structure Grid (b : ℕ) where
  height : ℕ
  step : ℕ
  offset : ℕ
  n : ℕ
  atoms : ℕ
  ranks : ℕ
  geometry : ℕ
  cut : ℕ → ℕ
  twin : ℕ → Twin b

variable {G : Grid b}

def span (h : ℕ) := 6*2^h-5

theorem span_pos (h : ℕ) : 0 < span h := by
  have hx : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  unfold span;omega

theorem span_succ (h : ℕ) : span (h+1)=2*span h+5 := by
  have hx : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
  unfold span;rw [Nat.pow_succ];omega

def delta (G : Grid b) (h : ℕ) := (span h+1)*G.step
def atEnd (G : Grid b) (p h : ℕ) := p+span h*G.step
def middle (G : Grid b) (q : ℕ) := q+G.step+G.step+G.offset

theorem high_end (G : Grid b) (p h : ℕ) :
    atEnd G (p+G.step) h=p+delta G h := by
  rw [atEnd,delta,Nat.succ_mul];omega

theorem lower_end (G : Grid b) (p h : ℕ) :
    atEnd G (p+G.step+G.step+G.step) h=p+G.step+G.step+delta G h := by
  exact high_end _ _ _

theorem final_end (G : Grid b) (p h : ℕ) :
    atEnd G p (h+1)=p+delta G h+G.step+G.step+delta G h+G.step := by
  rw [atEnd,span_succ,Nat.add_mul,Nat.mul_assoc];simp only [delta,Nat.succ_mul];omega

def atom (G : Grid b) (p : ℕ) : Atom.Job :=
  ⟨G.n,G.atoms,p+G.step-8*G.n⟩

def plan (G : Grid b) : ℕ → ℕ → ℕ → Nested.Dispatch.Plan (Twin b)
 | 0,_,p => .leaf (atom G p) (p+G.step) (p+G.step+G.step)
 | h+1,j,p =>
   let q := p+delta G h
   let i := j+2^h
   .node (G.cut i) (p+G.step) (plan G h i (p+G.step)) (q+G.step+G.step)
     (G.twin i) (middle G q) (q+G.step+G.step+G.step)
     (plan G h j (q+G.step+G.step+G.step)) (atEnd G p (h+1)+G.step)

theorem dst (G : Grid b) (h j p : ℕ) : (plan G h j p).dst=atEnd G p h := by
  cases h with
  | zero => simp [plan,Nested.Dispatch.Plan.dst,atEnd,span]
  | succ h =>
    simp only [plan,Nested.Dispatch.Plan.dst]
    have stop (k j p : ℕ) : (plan G k j p).stop=atEnd G p k+G.step := by
      cases k <;> simp [plan,Nested.Dispatch.Plan.stop,atEnd,span]
    rw [stop,lower_end,final_end]

theorem stop (G : Grid b) (h j p : ℕ) : (plan G h j p).stop=atEnd G p h+G.step := by
  cases h <;> simp [plan,Nested.Dispatch.Plan.stop,atEnd,span]

def calls (G : Grid b) : ℕ → ℕ → ℕ → List Line
 | 0,_,p => [leafLine p (p+G.step) (atom G p)]
 | h+1,j,p =>
   let q := p+delta G h
   let i := j+2^h
   let v := q+G.step+G.step+G.step
   let w := middle G q
   let z := q+G.step+G.step+delta G h
   [projectLine p G.ranks (G.cut i) (p+G.step)] ++
     (calls G h i (p+G.step) ++
       ([joinLine false p q (q+G.step),⟨.cross,q+G.step,(G.twin i).addr,0,w⟩,
         projectLine w G.ranks (G.cut j) v] ++
         (calls G h j v ++ [joinLine true w z (z+G.step)])))

theorem calls_length (G : Grid b) (h j p : ℕ) :
    (calls G h j p).length = span h := by
  induction h generalizing j p with
  | zero => rfl
  | succ h ih =>
    simp only [calls,List.length_append,List.length_cons,List.length_nil,ih,span_succ];omega

theorem matches_script (G : Grid b) (h j p : ℕ) (g : Frozen) (floor : g.cut=G.cut j) :
    script (Dual.bus b left right shield') G.ranks (plan G h j p) g p=calls G h j p := by
  induction h generalizing j p g with
  | zero => rfl
  | succ h ih =>
    simp only [plan,script,Routed,dst,stop,high_end]
    rw [ih _ _ (Nested.high g _) rfl,ih _ _ g floor]
    simp only [calls,List.append_assoc,List.cons_append,List.nil_append]
    rw [floor]
    rfl

theorem pivot_bit (h j : ℕ) (aligned : 2^(h+1) ∣ j) :
    j &&& 2^h=0 ∧ (j+2^h) &&& 2^h=2^h := by
  obtain ⟨a,rfl⟩ := aligned
  rw [Nat.pow_succ,Nat.mul_assoc,← Nat.mul_succ]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases eq : k=h
    · subst k
      rw [Nat.testBit_and,Nat.testBit_two_pow_mul,Nat.sub_self,Nat.testBit_zero]
      simp
    · rw [Nat.testBit_and,Nat.testBit_two_pow];simp [Ne.symm eq]
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases eq : k=h
    · subst k
      rw [Nat.testBit_and,Nat.testBit_two_pow_mul,Nat.sub_self,Nat.testBit_zero]
      simp [Nat.add_mod]
    · rw [Nat.testBit_and,Nat.testBit_two_pow];simp [Ne.symm eq]

end WMI.Search.Build

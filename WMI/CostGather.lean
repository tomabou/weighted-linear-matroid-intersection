import WMI.CostColumnCopy

/-!
# Gather only the retained columns

Registers 191 and 192 point to a resident profile tape [k,j₀,…,jₖ₋₁]
and disjoint destination respectively. The output is k consecutive
records [prepared signed objective, A₀j[0], A₁j[0], …, A₀j[r−1], A₁j[r−1]].
Dummy objectives are views at original addresses scratch+n+i; they
are deliberately not recomputed using k. The original header, input
matrices, prepared objective tape and label profile are untouched.
-/
namespace WMI.Cost.Gather
open WMI.RAM WMI.Contract WMI.Cold

variable {F : Type} {q b r n k d P G i m : ℕ}
variable {e : F → Fin q} {a : Problem F r n} {s t start : State b} {label : Fin k → Fin n}

def size (r : ℕ) := 1+2*r
def obj (r G j : ℕ) := G + size r*j
def cells (r G j : ℕ) := obj r G j+1
def selected (P j : ℕ) := P+1+j

structure Input (s : State b) (P G : ℕ) (label : Fin k → Fin n) (r : ℕ) : Prop where
  loadP : s.reg 191 = word b P
  loadG : s.reg 192 = word b G
  h₀ : s.mem (word b 0) = word b r
  h₁ : s.mem (word b 1) = word b n
  count : s.mem (word b P) = word b k
  label : ∀ j, s.mem (word b (selected P j.val)) = word b (label j).val

structure Room (b r n k P G : ℕ) : Prop where
  original : scratch r n + n+r ≤ P
  profile : P+1+k ≤ G
  endFit : G + size r*k < 2^b

def setup : List Op := Cold.boot ++
  [.load 112 191, .alu .add 113 191 201,.mov 114 192,
   .alu .add 116 203 203,.alu .add 116 116 201,
   .mov 105 204,.mov 106 201]
def stage : List Op :=
  [.load 117 113,.alu .add 118 117 207,.load 118 118,.store 114 118,
   .mov 101 203,.alu .add 102 117 205,.alu .add 103 117 206,.alu .add 104 114 201]
def next : List Op := [.alu .sub 112 112 201,.alu .add 113 113 201,.alu .add 114 114 116]
def body := Cmd.seq (block stage) (.seq ColumnCopy.code (block next))
def code := Cmd.seq (block setup) (.loop 112 body)
def clocks (r k : ℕ) := 17+(11*r+14)*k

structure ABI (s : State b) (r n k P G j : ℕ) : Prop where
  one : s.reg 201 = word b 1
  rank : s.reg 203 = word b r
  left : s.reg 205 = word b (Cold.left n)
  right : s.reg 206 = word b (Cold.right r n)
  prepare : s.reg 207 = word b (scratch r n)
  cols : s.reg 105 = word b n
  unit : s.reg 106 = word b 1
  rem : s.reg 112 = word b (k-j)
  profile : s.reg 113 = word b (selected P j)
  obj : s.reg 114 = word b (obj r G j)
  size : s.reg 116 = word b (size r)

structure Copy (start s : State b) (r G : ℕ) (label : Fin k → Fin n) (j : Fin k) : Prop where
  obj : s.mem (word b (obj r G j.val)) = start.mem (word b (scratch r n+(label j).val))
  left : ∀ z<r, s.mem (word b (cells r G j.val+2*z)) =
    start.mem (word b (Cold.left n+(label j).val+z*n))
  right : ∀ z<r, s.mem (word b (cells r G j.val+2*z+1)) =
    start.mem (word b (Cold.right r n+(label j).val+z*n))

structure Progress (start s : State b) (r P G : ℕ) (label : Fin k → Fin n) (i : ℕ) : Prop where
  abi : ABI s r n k P G i
  done : ∀ j : Fin k, j.val < i → Copy start s r G label j
  frame : ∀ a : Word b, a.val < G ∨ obj r G i ≤ a.val → s.mem a = start.mem a

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

theorem begin_pass (h : Input s P G label r) :
    Progress s (execute setup s) r P G label 0 := by
  let t := execute setup s
  have hl : t.reg 205 = word b (Cold.left n) := by
    change Bin.eval .add (word b 2) (s.mem (word b 1)) = _
    rw [h.h₁,add];rfl
  have ha : t.reg 208 = word b (r*n) := by
    change Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)) = _
    rw [h.h₀,h.h₁]
    apply Fin.ext
    simp only [Bin.eval,word_val,←Nat.mul_mod]
  have hr : t.reg 206 = word b (Cold.right r n) := by
    change Bin.eval .add (t.reg 205) (t.reg 208) = _
    rw [hl,ha,add];rfl
  have hs : t.reg 207 = word b (scratch r n) := by
    change Bin.eval .add (t.reg 206) (t.reg 208) = _
    rw [hr,ha,add];rfl
  refine ⟨⟨rfl,h.h₀,hl,hr,hs,h.h₁,rfl,?_,?_,?_,?_⟩,fun i hi => False.elim (by omega),fun _ _ => rfl⟩
  · change s.mem (s.reg 191) = _
    rw [h.loadP,h.count,Nat.sub_zero]
  · change Bin.eval .add (s.reg 191) (word b 1) = _
    rw [h.loadP,add];rfl
  · exact h.loadG
  · change Bin.eval .add (Bin.eval .add (s.mem (word b 0)) (s.mem (word b 0))) (word b 1) = _
    rw [h.h₀,add,add]
    congr 1
    unfold size
    omega

theorem stage_spec (h : ABI s r n k P G i) (w : Word b) :
    (execute stage s).mem w = if w = word b (obj r G i) then
      s.mem (word b (scratch r n + (s.mem (word b (selected P i))).val)) else s.mem w := by
  change (if w = s.reg 114 then s.mem (Bin.eval .add (s.mem (s.reg 113)) (s.reg 207)) else s.mem w) = _
  rw [h.obj,h.profile,h.prepare,←word_round (s.mem (word b (selected P i))),add]
  simp only [word_round,Nat.add_comm]

private theorem notWrite {j : Reg} (hj : 110 ≤ j.val ∨ j=105 ∨ j=106) :
    (execute ColumnCopy.body s).reg j = s.reg j := by
  unfold ColumnCopy.body
  simp only [execute_cons,execute_nil,Op.exec,State.write_reg]
  have hn (z : Reg) (h₁ : z ≠ 105) (h₂ : z ≠ 106) (h₃ : z.val < 110) : j ≠ z := by
    intro he
    subst j
    rcases hj with he|he|he
    · omega
    · exact h₁ he
    · exact h₂ he
  simp only [State.write_reg,State.put_ne _ _ (hn 101 (by decide) (by decide) (by decide)),
    State.put_ne _ _ (hn 102 (by decide) (by decide) (by decide)),
    State.put_ne _ _ (hn 103 (by decide) (by decide) (by decide)),
    State.put_ne _ _ (hn 104 (by decide) (by decide) (by decide)),
    State.put_ne _ _ (hn 107 (by decide) (by decide) (by decide)),
    State.put_ne _ _ (hn 108 (by decide) (by decide) (by decide)),
    State.put_ne _ _ (hn 109 (by decide) (by decide) (by decide))]

private theorem block_final (ops : List Op) (h : Exec (block ops) s m t) :
    t = execute ops s := by
  induction ops generalizing s m t with
  | nil => cases h; rfl
  | cons op ops ih =>
    cases h with
    | seq h₁ h₂ => cases h₁; exact ih h₂

theorem preserve {j : Reg} (hj : 110 ≤ j.val ∨ j=105 ∨ j=106)
    (h : Exec ColumnCopy.code s m t) : t.reg j = s.reg j := by
  generalize hc : ColumnCopy.code = c at h
  induction h with
  | stop => rfl
  | more _ hstep _ _ ih =>
    injection hc with _ hb
    subst_vars
    exact (ih rfl).trans (show _ = _ from by rw [block_final _ hstep]; exact notWrite hj)
  | skip | op | seq | yes | no => cases hc

theorem staged (h : ABI s r n k P G i) (z : ℕ)
    (hz : s.mem (word b (selected P i)) = word b z) :
    ColumnCopy.Input (execute stage s) r n (cells r G i) (Cold.left n+z) (Cold.right r n+z) := by
  refine ⟨h.rank,?_,?_,?_,h.cols,h.unit⟩
  · change Bin.eval .add (s.mem (s.reg 113)) (s.reg 205) = _
    rw [h.profile,hz,h.left,add,Nat.add_comm]
  · change Bin.eval .add (s.mem (s.reg 113)) (s.reg 206) = _
    rw [h.profile,hz,h.right,add,Nat.add_comm]
  · change Bin.eval .add (s.reg 114) (s.reg 201) = _
    rw [h.obj,h.one,add]; rfl

theorem after_next (h : ABI s r n k P G i)
    (he : Exec ColumnCopy.code (execute stage s) m t) (hi : i<k)
    (room : Room b r n k P G) : ABI (execute next t) r n k P G (i+1) := by
  have hf := room.endFit
  have hg := room.profile
  have same (j : Reg) (hj : 110 ≤ j.val ∨ j=105 ∨ j=106)
      (h' : (execute stage s).reg j = s.reg j) : t.reg j = s.reg j :=
    (preserve hj he).trans h'
  have h₁ := (same 201 (by decide) rfl).trans h.one
  have hr := (same 112 (by decide) rfl).trans h.rem
  refine ⟨h₁,(same 203 (by decide) rfl).trans h.rank,(same 205 (by decide) rfl).trans h.left,
    (same 206 (by decide) rfl).trans h.right,(same 207 (by decide) rfl).trans h.prepare,
    (same 105 (by decide) rfl).trans h.cols,(same 106 (by decide) rfl).trans h.unit,?_,?_,?_,
    (same 116 (by decide) rfl).trans h.size⟩
  · change Bin.eval .sub (t.reg 112) (t.reg 201) = _
    rw [h₁]
    have hh : (t.reg 112).val = k-i-1+1 := by rw [hr,word_exact (by omega)];omega
    apply Fin.ext
    rw [Digit.dec hh,word_exact (by omega)]
    omega
  · change Bin.eval .add (t.reg 113) (t.reg 201) = _
    rw [same 113 (by decide) rfl,h.profile,h₁,add]
    rfl
  · change Bin.eval .add (t.reg 114) (t.reg 116) = _
    rw [same 114 (by decide) rfl,same 116 (by decide) rfl,h.obj,h.size,add]
    congr 1
    simp only [obj,Nat.mul_add,Nat.mul_one,Nat.add_assoc]


theorem one (hi : i<k) (h : Progress start s r P G label i)
    (hs : Input start P G label r) (room : Room b r n k P G) :
    ∃ t, Exec body s (11*r+12) t ∧ Progress start t r P G label (i+1) := by
  let j : Fin k := ⟨i,hi⟩
  let z := (label j).val
  let u := execute stage s
  have hz : z<n := (label j).isLt
  have hN : 0<n := by omega
  have hr : scratch r n+n+r ≤ P := room.original
  have hp := room.profile
  have he := room.endFit
  have hm : obj r G i + size r = obj r G (i+1) := by simp only [obj,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  have ho : obj r G (i+1) ≤ obj r G k :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hsize : 0<size r := by unfold size;omega
  have hg : G ≤ obj r G i := Nat.le_add_right _ _
  have hcell : cells r G i+2*r = obj r G (i+1) := by rw [←hm]; simp only [cells,size,Nat.add_assoc]
  have hend : obj r G (i+1) < 2^b := by
    have heq : obj r G k = G + size r*k := rfl
    omega
  have hget : s.mem (word b (selected P i)) = word b z := by
    rw [h.frame _ (Or.inl (by rw [word_exact (by unfold selected;omega)]; unfold selected;omega))]
    exact hs.label j
  have fr (w : Word b) (hw : w ≠ word b (obj r G i)) : u.mem w = s.mem w := by
    rw [stage_spec h.abi,ite_eq_right hw]
  have el : Cold.left n+z+r*n ≤ cells r G i := by unfold scratch Cold.right at hr;unfold cells;omega
  have er : Cold.right r n+z+r*n ≤ cells r G i := by unfold scratch at hr;unfold cells;omega
  obtain ⟨t,ht,c⟩ := ColumnCopy.execution (staged h.abi z hget) ⟨el,er,by rw [hcell];exact hend⟩ hN
  have abi := after_next h.abi ht hi room
  let v := execute next t
  have keep (w : Word b) (hw : w.val < obj r G i ∨ obj r G (i+1) ≤ w.val) :
      v.mem w = s.mem w := by
    have hh : w.val ≠ obj r G i := by omega
    change t.mem w = _
    rw [c.frame _ (by unfold cells at *; omega),fr _]
    intro heq
    exact hh (by rw [heq,word_exact (by omega)])
  have pull (w : Word b) (hw : w.val < G) : u.mem w = start.mem w :=
    (fr _ (by intro heq; rw [heq,word_exact (by omega)] at hw;omega)).trans (h.frame _ (.inl hw))
  refine ⟨v,?_,abi,?_,?_⟩
  · rw [show 11*r+12 = 8+((11*r+1)+3) by omega]
    exact Exec.seq (block_exec stage _) (Exec.seq ht (block_exec next _))
  · intro l hli
    by_cases hsame : l.val=i
    · have hl : l=j := Fin.ext hsame
      subst l
      refine ⟨?_,?_,?_⟩
      · change t.mem (word b (obj r G i)) = _
        rw [c.frame _ (Or.inl (by rw [word_exact (by omega)]; exact Nat.lt_succ_self _)),
          stage_spec h.abi,ite_eq_left rfl,hget,word_exact (by omega)]
        exact h.frame _ (Or.inl (by rw [word_exact (by omega)];omega))
      · intro a ha
        change t.mem (word b (cells r G i+2*a)) = _
        rw [(c.done a ha).1]
        have hmul : (a+1)*n ≤ r*n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hmul
        have hu : Cold.left n+z+a*n < G := by unfold scratch Cold.right at hr;omega
        exact pull _ (by rw [word_exact (by omega)];exact hu)
      · intro a ha
        change t.mem (word b (cells r G i+2*a+1)) = _
        rw [(c.done a ha).2]
        have hmul : (a+1)*n ≤ r*n := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hmul
        have hu : Cold.right r n+z+a*n < G := by unfold scratch at hr;omega
        exact pull _ (by rw [word_exact (by omega)];exact hu)
    · have hl : l.val+1 ≤ i := by omega
      have hcap : obj r G (l.val+1) ≤ obj r G i :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _
      have hs' : obj r G l.val + size r = obj r G (l.val+1) := by
        simp only [obj,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
      have old := h.done l (by omega)
      refine ⟨?_,?_,?_⟩
      · rw [keep _ (.inl (by rw [word_exact (by omega)];omega))]
        exact old.obj
      · intro a ha
        rw [keep _ (.inl (by unfold size cells at *; rw [word_exact (by omega)];omega))]
        exact old.left a ha
      · intro a ha
        rw [keep _ (.inl (by unfold size cells at *; rw [word_exact (by omega)];omega))]
        exact old.right a ha
  · intro w hw
    exact (keep w (by omega)).trans (h.frame _ (by omega))

theorem scan (hs : Input start P G label r) (room : Room b r n k P G)
    (h : Progress start s r P G label i) (hk : i+m=k) :
    ∃ t, Exec (.loop 112 body) s ((11*r+14)*m+1) t ∧ Progress start t r P G label k := by
  induction m generalizing i s with
  | zero =>
    have he : i=k := by omega
    subst i
    exact ⟨s,Exec.stop (by rw [h.abi.rem,Nat.sub_self]),h⟩
  | succ m ih =>
    have hspace := room.endFit
    have hoff := room.profile
    have hn : s.reg 112 ≠ word b 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [h.abi.rem,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨u,hu,w⟩ := one (by omega) h hs room
    obtain ⟨t,ht,hf⟩ := ih w (by omega)
    rw [show (11*r+14)*(m+1)+1 = 1+(11*r+12)+1+((11*r+14)*m+1) by simp only [Nat.mul_add, Nat.mul_one]; omega]
    exact ⟨t,Exec.more hn hu ht,hf⟩

theorem execution (h : Input s P G label r) (room : Room b r n k P G) :
    ∃ t, Exec code s (clocks r k) t ∧ Progress s t r P G label k := by
  obtain ⟨t,ht,p⟩ := scan h room (begin_pass h) (Nat.zero_add _)
  rw [show clocks r k=16+((11*r+14)*k+1) by unfold clocks;omega]
  exact ⟨t, Exec.seq (block_exec setup _) ht, p⟩

end WMI.Cost.Gather


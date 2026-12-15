import WMI.CostLink

/-!
# Commit a certified last matching to Contract.output

The loop scans the first basis array, writing labels to output addresses
1 through r and accumulating "all labels < n" as a product of bits.
A tag is written at address zero *after* the loop. Infeasibility follows
from the exact final objective and admissibility, not from a dummy in
an intermediate scale. Once the tag is zero, payload cells are ignored.
-/
namespace WMI.Cost.Decode
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Slots

variable {b r n j k : ℕ} {s t : State b} {p : Fin r → Fin n ⊕ Fin r}

def setup : List Op := Slots.setup ++ [.mov 181 175,.mov 182 175]
def body : List Op :=
  [.load 183 172,.alu .lt 184 183 180,.alu .mul 181 181 184,.store 182 183,
   .alu .add 182 182 175,.alu .add 172 172 175,.alu .sub 171 171 175]
def commit : Op := .store 177 181
def code := Cmd.seq (block setup) (.seq (.loop 171 (block body)) (.op commit))
def clocks (r : ℕ) := 9*r+28

def Good (p : Fin r → Fin n ⊕ Fin r) (j : ℕ) :=
  ∀ i : Fin r, i.val < j → (p i).isLeft = true

noncomputable def flag (p : Fin r → Fin n ⊕ Fin r) (j : ℕ) : ℕ := by
  classical
  exact if Good p j then 1 else 0

theorem flag_zero (p : Fin r → Fin n ⊕ Fin r) : flag p 0 = 1 := by
  have h : Good p 0 := fun _ hi => False.elim (by omega)
  rw [flag,ite_eq_left h]

theorem inc (hj : j<r) :
    Good p (j+1) ↔ Good p j ∧ Prepare.idx (p ⟨j,hj⟩) < n := by
  have hi (i : Fin r) : (p i).isLeft = true ↔ Prepare.idx (p i) < n := by
    cases p i with
    | inl z => exact iff_of_true rfl z.isLt
    | inr z => exact iff_of_false (by change false ≠ true;decide) (by simp only [Prepare.idx]; omega)
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega),(hi _).mp (h ⟨j,hj⟩ (by simp))⟩
  · rintro ⟨h,hp⟩ i hi'
    by_cases he : i.val=j
    · have hq : i = ⟨j,hj⟩ := Fin.ext he
      rw [hq]
      exact (hi _).mpr hp
    exact h i (by omega)

theorem flag_step (hj : j<r) :
    flag p j * (if Prepare.idx (p ⟨j,hj⟩) < n then 1 else 0) = flag p (j+1) := by
  have h := inc (p := p) hj
  unfold flag
  split_ifs <;> grind

structure Input (s : State b) (p : Fin r → Fin n ⊕ Fin r) : Prop where
  h₀ : s.mem (word b 0) = word b r
  h₁ : s.mem (word b 1) = word b n
  space : base r n+10*r < 2^b
  labels : ∀ i, Transfer.pl s r n i.val = Prepare.idx (p i)

structure Prefix (s : State b) (p : Fin r → Fin n ⊕ Fin r) (j : ℕ) : Prop where
  rem : s.reg 171 = word b (r-j)
  src : s.reg 172 = word b (base r n+8*r+j)
  one : s.reg 175 = word b 1
  zero : s.reg 177 = word b 0
  cols : s.reg 180 = word b n
  acc : s.reg 181 = word b (flag p j)
  dst : s.reg 182 = word b (j+1)
  labels : ∀ i, Transfer.pl s r n i.val = Prepare.idx (p i)
  written : ∀ i : Fin r, i.val < j → (s.mem (word b (i.val+1))).val = Prepare.idx (p i)

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

theorem begin_pass (h : Input s p) : Prefix (execute setup s) p 0 := by
  have hp := Slots.begin_pass h.h₀ h.h₁
  refine ⟨hp.ready.remaining, hp.ready.weight,hp.ready.one,hp.ready.zero,h.h₁,
    ?_,hp.ready.one,h.labels,?_⟩
  · rw [flag_zero]
    exact hp.ready.one
  · intro _ hi; omega

theorem read (h : Prefix s p j) (hj : j<r) :
    (s.mem (s.reg 172)).val = Prepare.idx (p ⟨j,hj⟩) := by
  rw [h.src]
  exact h.labels ⟨j,hj⟩

theorem write (h : Prefix s p j) (hj : j<r) (hs : base r n+10*r < 2^b)
    (z : ℕ) (hz : z < 2^b) :
    ((execute body s).mem (word b z)).val =
      if z = j+1 then Prepare.idx (p ⟨j,hj⟩) else (s.mem (word b z)).val := by
  have hh : (word b z = s.reg 182) ↔ z=j+1 := by
    rw [h.dst,Fin.ext_iff,word_exact hz,word_exact (by omega)]
  change (if word b z = s.reg 182 then s.mem (s.reg 172) else s.mem (word b z)).val = _
  by_cases he : z=j+1
  · rw [ite_eq_left (hh.mpr he),ite_eq_left he,read h hj]
  · rw [ite_eq_right (mt hh.mp he),ite_eq_right he]

theorem one (h : Prefix s p j) (hj : j<r) (hs : base r n+10*r < 2^b) :
    Prefix (execute body s) p (j+1) := by
  have hf := (Slots.space hs).1
  refine ⟨?_,?_,h.one,h.zero,h.cols,?_,?_,?_,?_⟩
  · change Bin.eval .sub (s.reg 171) (s.reg 175) = _
    rw [h.one]
    have hc : (s.reg 171).val = r-j-1+1 := by
      rw [h.rem,word_exact (by omega)]
      omega
    apply Fin.ext
    rw [Digit.dec hc,word_exact (by omega)]
    omega
  · change Bin.eval .add (s.reg 172) (s.reg 175) = _
    rw [h.src,h.one,add,Nat.add_assoc]
  · change Bin.eval .mul (s.reg 181) (Bin.eval .lt (s.mem (s.reg 172)) (s.reg 180)) = _
    rw [h.acc,h.cols]
    have he : Bin.eval .lt (s.mem (s.reg 172)) (word b n) =
        word b (if Prepare.idx (p ⟨j,hj⟩) < n then 1 else 0) := by
      rw [Bin.eval,read h hj,word_exact (by omega)]
    rw [he,mul,flag_step]
  · change Bin.eval .add (s.reg 182) (s.reg 175) = _
    rw [h.dst,h.one,add]
  · intro i
    unfold Transfer.pl Transfer.lpos
    rw [write h hj hs _ (by omega),ite_eq_right (by omega : ¬base r n + 8*r + i.val = j+1)]
    exact h.labels i
  · intro i hi
    rw [write h hj hs _ (by omega)]
    by_cases he : i.val=j
    · rw [ite_eq_left (by omega : i.val+1=j+1), show (⟨j,hj⟩ : Fin r) = i by exact Fin.ext he.symm]
    · rw [ite_eq_right (by omega : ¬i.val+1=j+1),h.written i (by omega)]

theorem scan (pre : Prefix s p j) (h : base r n+10*r < 2^b) (hk : j+k=r) :
    ∃ t, Exec (.loop 171 (block body)) s (9*k+1) t ∧ Prefix t p r := by
  induction k generalizing s j with
  | zero =>
    have he : j=r := by omega
    subst j
    have hc : s.reg 171 = word b 0 := by rw [pre.rem,Nat.sub_self]
    exact ⟨s,Exec.stop hc, pre⟩
  | succ k ih =>
    have hn : s.reg 171 ≠ word b 0 := by
      intro hx
      have hv := congrArg Fin.val hx
      rw [pre.rem,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨t,ht,done⟩ := ih (one pre (by omega) h) (by omega)
    rw [show 9*(k+1)+1 = 1+7+1+(9*k+1) by omega]
    exact ⟨t, Exec.more hn (block_exec body _) ht, done⟩

theorem store (h : Prefix s p r) (hs : base r n+10*r < 2^b) :
    Contract.output b r n (commit.exec s) (GX.decode p) := by
  have htag : (commit.exec s).mem (word b 0) = word b (flag p r) := by
    change (s.write (s.reg 177) (s.reg 181)).mem _ = _
    rw [h.zero,h.acc,State.write_eq]
  unfold GX.decode
  split
  next all =>
    have hg : Good p r := fun i _ => all i
    rw [flag,ite_eq_left hg] at htag
    refine ⟨htag,?_⟩
    intro i
    have hn : word b (i.val+1) ≠ word b 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    change ((s.write (s.reg 177) (s.reg 181)).mem (word b (i.val+1))).val = _
    rw [h.zero, State.write_ne _ _ hn,h.written i i.isLt]
    exact congrArg Prepare.idx (Sum.inl_getLeft (p i) (all i)).symm
  next bad =>
    have hg : ¬Good p r := fun g => bad (fun i => g i i.isLt)
    rw [flag,ite_eq_right hg] at htag
    exact htag

theorem execution (h : Input s p) :
    ∃ t, Exec code s (clocks r-1) t ∧ Contract.output b r n t (GX.decode p) := by
  obtain ⟨t,he,v⟩ := scan (begin_pass h) h.space (Nat.zero_add r)
  rw [show clocks r-1=25+((9*r+1)+1) by unfold clocks;omega]
  exact ⟨_,Exec.seq (block_exec setup s) (Exec.seq he Exec.op),store v h.space⟩

variable {F : Type} [Field F] {a : Problem F r n} {d : ℕ}

/-- The mathematical premise is a final exact-scale perfect matching;
a pre-final label array does not suffice for a correctness claim. -/
theorem certified (ha : a.admissible d) (m : Trace.Match a d 0)
    (h : Input s m.b) :
    ∃ t, Exec code s (clocks r-1) t ∧ Contract.output b r n t (GX.decode m.b) ∧
      a.correct (GX.decode m.b) := by
  obtain ⟨t,he,ho⟩ := execution h
  exact ⟨t,he,ho,Trace.Chain.correct ha (.done m)⟩

theorem compiled (ha : a.admissible d) (m : Trace.Match a d 0)
    (h : Input s m.b) (text : code.span < 2^b) :
    ∃ t, run (compile code) (clocks r) (word b 0) s = some t ∧
      Contract.output b r n t (GX.decode m.b) ∧ a.correct (GX.decode m.b) := by
  obtain ⟨t,he,ho,hc⟩ := certified ha m h
  have hr := he.run_compile text
  rw [Nat.sub_add_cancel (by unfold clocks; omega)] at hr
  exact ⟨t,hr,ho,hc⟩

theorem chain (ha : a.admissible d) {i : ℕ} {m : Trace.Match a d i}
    (c : Trace.Chain a d i m) (h : Input s c.finish.b) :
    ∃ t, Exec code s (clocks r-1) t ∧ Contract.output b r n t c.answer ∧ a.correct c.answer :=
  certified ha c.finish h

end WMI.Cost.Decode


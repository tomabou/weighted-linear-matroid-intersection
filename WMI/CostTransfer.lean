import WMI.CostBoot

/-!
# In-place singleton transfer between scales

After the permanent Double pass the old basis arrays are unchanged.
For each physical slot j, follow its two old pointers independently,
copy each already doubled price from the corresponding permanent
endpoint, then replace *both* old slot labels by m+j. No sorting of
the right basis or assumption that its slots follow the left order.
-/
namespace WMI.Cost.Transfer

open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Slots
variable {b r n j k : ℕ} {s t start : State b}

def lpos (r n i : ℕ) := base r n + 8*r+i
def rpos (r n i : ℕ) := base r n + 8*r+r+i
def pl (s : State b) (r n i : ℕ) := (s.mem (word b (lpos r n i))).val
def pr (s : State b) (r n i : ℕ) := (s.mem (word b (rpos r n i))).val

def srcL (s : State b) (r n i : ℕ) := s.mem (word b ((First.layout r n).key+8*pl s r n i))
def srcR (s : State b) (r n i : ℕ) := s.mem (word b ((First.layout r n).key+8*pr s r n i+4))

def lhsKey (s : State b) (r n i : ℕ) : Adjust.Entry := ⟨⟨Signed.dec (srcL s r n i),1,false⟩,0⟩
def rhsKey (s : State b) (r n i : ℕ) : Adjust.Entry := ⟨⟨Signed.dec (srcR s r n i),0,false⟩,0⟩

structure Linked (start s : State b) (r n i : ℕ) : Prop where
  lhs : (s.mem (word b (base r n+8*r+i))).val = n+r+i
  rhs : (s.mem (word b (base r n+8*r+r+i))).val = n+r+i
  left : Adjust.At s (base r n+8*i) (lhsKey start r n i)
  right : Adjust.At s (base r n+8*i+4) (rhsKey start r n i)

structure Prefix (start s : State b) (r n j : ℕ) : Prop where
  ready : Double.Ready s (layout r n) 0 j r
  l : s.reg 220 = word b (n+r+j)
  rgt : s.reg 223 = word b (n+r+j)
  first : s.reg 186 = word b (First.layout r n).key
  eight : s.reg 187 = word b 8
  done : ∀ i<j, Linked start s r n i
  todo : ∀ i, j ≤ i → i < r → pl s r n i = pl start r n i ∧ pr s r n i = pr start r n i
  frame : ∀ z : Word b, z.val < base r n ∨ base r n + 10*r ≤ z.val → s.mem z = start.mem z

def seek : List Op := [.lit 187 8,.alu .mul 186 187 220,.alu .sub 186 174 186]
def fetch : List Op :=
  [.load 221 172,.alu .mul 221 187 221,.alu .add 221 186 221,.load 221 221,
   .load 222 173,.alu .mul 222 187 222,.alu .add 222 186 222,.alu .add 222 222 176,.load 222 222]
def body := Cmd.seq (block fetch) Slots.body
def code := Cmd.seq (block Slots.setup) (.seq (block seek) (.loop 171 body))

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

private theorem sub {x y : ℕ} (h : x ≤ y) (hf : y < 2^b) :
    Bin.eval .sub (word b y) (word b x) = word b (y-x) := by
  apply Fin.ext
  rw [Bin.eval, word_exact hf, word_exact (h.trans_lt hf), word_val,
    show y+2^b-x=y-x+2^b by omega, Nat.add_mod_right, word_val]

theorem begin_pass (h₀ : s.mem (word b 0) = word b r) (h₁ : s.mem (word b 1) = word b n)
    (hs : base r n+10*r < 2^b) :
    Prefix s (execute seek (execute Slots.setup s)) r n 0 := by
  have hp := Slots.begin_pass h₀ h₁
  have h := hp.ready
  refine ⟨⟨h.remaining,h.weight,h.flag,h.key,h.objective,h.bit,h.one,h.four,h.zero⟩,
    hp.l,hp.rgt,?_,rfl,fun i hi => False.elim (by omega),fun _ _ _ => ⟨rfl,rfl⟩,fun _ _ => rfl⟩
  let t := execute Slots.setup s
  have hk : t.reg 174 = word b (base r n) := h.key
  have hl : t.reg 220 = word b (n+r) := hp.l
  change Bin.eval .sub (t.reg 174) (Bin.eval .mul (word b 8) (t.reg 220)) = _
  rw [hk,hl,mul,sub (by unfold base; omega) (by omega)]
  congr 1
  simp only [base,First.layout]
  omega

def Bounded (s : State b) (r n : ℕ) := ∀ i<r, pl s r n i < n+r ∧ pr s r n i < n+r

theorem selected (p : Prefix start s r n j) (bs : Bounded start r n)
    (h : base r n+10*r < 2^b) (hj : j < r) :
    (execute fetch s).reg 221 = srcL start r n j ∧ (execute fetch s).reg 222 = srcR start r n j := by
  have h₁ : s.mem (s.reg 172) = word b (pl start r n j) := by
    rw [p.ready.weight,← (p.todo _ le_rfl hj).1,pl,word_round]
    rfl
  have h₂ : s.mem (s.reg 173) = word b (pr start r n j) := by
    rw [p.ready.flag,← (p.todo _ le_rfl hj).2,pr,word_round]
    rfl
  obtain ⟨bl,br⟩ := bs j hj
  have hframe (z : ℕ) (hz : z < base r n) : s.mem (word b z) = start.mem (word b z) :=
    p.frame _ (Or.inl (by rw [word_exact (by omega)]; exact hz))
  constructor
  · change s.mem (Bin.eval .add (s.reg 186) (Bin.eval .mul (s.reg 187) (s.mem (s.reg 172)))) = _
    rw [p.first,p.eight,h₁,mul,add,hframe _ (by simp only [base,First.layout]; omega)]
    rfl
  · change s.mem (Bin.eval .add (Bin.eval .add (s.reg 186)
      (Bin.eval .mul (s.reg 187) (s.mem (s.reg 173)))) (s.reg 176)) = _
    rw [p.first,p.eight,p.ready.four,h₂,mul,add,add,hframe _ (by simp only [base,First.layout]; omega)]
    rfl

theorem fetched (p : Prefix start s r n j) : Prefix start (execute fetch s) r n j := by
  have h := p.ready
  refine ⟨⟨h.remaining,h.weight,h.flag,h.key,h.objective,h.bit,h.one,h.four,h.zero⟩,
    p.l,p.rgt,p.first,p.eight,?_,p.todo,p.frame⟩
  intro i hi
  have u := p.done i hi
  exact ⟨u.lhs,u.rhs,⟨u.left.price,u.left.priority,u.left.distance,u.left.edited⟩,
    ⟨u.right.price,u.right.priority,u.right.distance,u.right.edited⟩⟩

theorem write (pre : Prefix start s r n j)
    (lp : s.reg 221 = srcL start r n j) (rp : s.reg 222 = srcR start r n j)
    (h : base r n + 10*r < 2^b) (hj : j < r) (z : ℕ) (hz : z < 2^b) :
    (update s).mem (word b z) =
      if z = base r n+8*j+7 then word b 0 else
      if z = base r n+8*j+6 then word b 0 else
      if z = base r n+8*j+5 then word b 0 else
      if z = base r n+8*j+4 then srcR start r n j else
      if z = base r n+8*j+3 then word b 0 else
      if z = base r n+8*j+2 then word b 0 else
      if z = base r n+8*j+1 then word b 1 else
      if z = base r n+8*j then srcL start r n j else
      if z = base r n+8*r+r+j then word b (n+r+j) else
      if z = base r n+8*r+j then word b (n+r+j) else s.mem (word b z) := by
  change (execute Double.save s).mem (word b z) = _
  rw [Double.save_mem pre.ready]
  simp (disch := omega) only [Double.written,layout,Fin.ext_iff,word_exact,pre.l,pre.rgt,lp,rp]

theorem one (pre : Prefix start s r n j)
    (lp : s.reg 221 = srcL start r n j) (rp : s.reg 222 = srcR start r n j) (h : base r n + 10*r < 2^b) (hj : j < r) :
    Exec Slots.body s 24 (update s) ∧ Prefix start (update s) r n (j+1) := by
  obtain ⟨hn,ht⟩ := space h
  have g := Double.advance pre.ready hj (by omega)
  refine ⟨Exec.seq (block_exec Double.save s) (block_exec nextLabel _),
    ⟨g.remaining,g.weight,g.flag,g.key,g.objective,g.bit,g.one,g.four,g.zero⟩,
    ?_,?_,pre.first,pre.eight,?_,?_,?_⟩
  · change Bin.eval .add (s.reg 220) (s.reg 175) = _
    rw [pre.l,pre.ready.one,add,Nat.add_assoc]
  · change Bin.eval .add (s.reg 223) (s.reg 175) = _
    rw [pre.rgt,pre.ready.one,add,Nat.add_assoc]
  · intro i hi
    by_cases he : i=j
    · subst i
      refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
      all_goals
        rw [write pre lp rp h hj _ (by omega)]
        simp (disch := omega) only [ite_true,ite_eq_right,word_exact]
      all_goals rfl
    · have prior := pre.done i (by omega)
      refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
      all_goals
        rw [write pre lp rp h hj _ (by omega)]
        simp (disch := omega) only [ite_eq_right]
      · exact prior.lhs
      · exact prior.rhs
      · exact prior.left.price
      · exact prior.left.priority
      · exact prior.left.distance
      · exact prior.left.edited
      · exact prior.right.price
      · exact prior.right.priority
      · exact prior.right.distance
      · exact prior.right.edited
  · intro i hi hr
    rw [← (pre.todo i (by omega) hr).1,← (pre.todo i (by omega) hr).2]
    simp only [pl,pr,lpos,rpos]
    rw [write pre lp rp h hj _ (by omega),write pre lp rp h hj _ (by omega)]
    simp (disch := omega) only [ite_eq_right,and_self]
  · intro z hz
    have he := write pre lp rp h hj z.val z.isLt
    rw [word_round] at he
    simpa (disch := omega) only [ite_eq_right,pre.frame z hz] using he

theorem scan (pre : Prefix start s r n j) (bs : Bounded start r n) (h : base r n+10*r < 2^b) (hk : j+k=r) :
    ∃ t, Exec (.loop 171 body) s (35*k+1) t ∧ Prefix start t r n r := by
  induction k generalizing s j with
  | zero =>
    have he : j=r := by omega
    subst j
    have hc : s.reg 171 = word b 0 := by rw [pre.ready.remaining,Nat.sub_self]
    exact ⟨s,Exec.stop hc, pre⟩
  | succ k ih =>
    have hn : s.reg 171 ≠ word b 0 := by
      intro hx
      have hv := congrArg Fin.val hx
      rw [pre.ready.remaining,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨hl,hr⟩ := selected pre bs h (by omega)
    obtain ⟨he,post⟩ := one (fetched pre) hl hr h (by omega)
    obtain ⟨t,ht,done⟩ := ih post (by omega)
    rw [show 35*(k+1)+1 = 1+33+1+(35*k+1) by omega]
    exact ⟨t, Exec.more hn (Exec.seq (block_exec fetch _) he) ht, done⟩

theorem execution (bs : Bounded s r n) (h₀ : s.mem (word b 0) = word b r) (h₁ : s.mem (word b 1) = word b n)
    (h : base r n+10*r < 2^b) :
    ∃ t, Exec code s (35*r+27) t ∧ Prefix s t r n r := by
  obtain ⟨t,ht,hp⟩ := scan (begin_pass h₀ h₁ h) bs h (Nat.zero_add r)
  rw [show 35*r+27 = 23+(3+(35*r+1)) by omega]
  exact ⟨t,Exec.seq (block_exec Slots.setup s) (Exec.seq (block_exec seek _) ht),hp⟩

end WMI.Cost.Transfer


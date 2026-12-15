import WMI.CostTransfer

/-!
# Composite in-place Double and singleton transfer

This module does not assume that the two previous bases appear in the
same order. L and R are their slot-to-label functions in memory. The
machine uses these resident labels; it is not given either function
as code, registers or an auxiliary table.
-/
namespace WMI.Cost.Reset

open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Slots

variable {b r n j k i : ℕ} {s t u : State b}
variable {xs : ℕ → Double.Item} {L R : ℕ → ℕ}

def pointers : List Op := Cold.boot ++
  [.alu .add 171 204 203,.mov 209 207,.alu .add 172 209 171,
   .alu .add 173 172 171,.alu .add 174 173 171] ++ Double.setup
def code := Cmd.seq (block pointers) (.seq (.loop 171 Double.body) Transfer.code)
def clocks (r n : ℕ) := 46*n+81*r+46

structure Input (s : State b) (r n i : ℕ) (xs : ℕ → Double.Item) (L R : ℕ → ℕ) : Prop where
  h₀ : s.mem (word b 0) = word b r
  h₁ : s.mem (word b 1) = word b n
  digit : (s.reg 210).val = i
  bits : 1 < b
  bit : i < b
  space : base r n+10*r < 2^b
  items : ∀ j<n+r, Double.Input s (First.layout r n) i j (xs j)
  lhs : ∀ k<r, Transfer.pl s r n k = L k ∧ L k < n+r
  rhs : ∀ k<r, Transfer.pr s r n k = R k ∧ R k < n+r

structure Output (s t : State b) (r n i : ℕ) (xs : ℕ → Double.Item) (L R : ℕ → ℕ) : Prop where
  frame : ∀ z : Word b, z.val < (First.layout r n).wt ∨ base r n+10*r ≤ z.val → t.mem z = s.mem z
  items : ∀ j<n+r, Double.Output t (First.layout r n) i j (xs j)
  lhs : ∀ k<r, Transfer.pl t r n k = n+r+k
  rhs : ∀ k<r, Transfer.pr t r n k = n+r+k
  left : ∀ k<r, Adjust.At t (base r n + 8*k) ⟨(xs (L k)).left,0⟩
  right : ∀ k<r, Adjust.At t (base r n + 8*k+4) ⟨(xs (R k)).right,0⟩

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

theorem prepare (h : Input s r n i xs L R) :
    Double.Prefix s (execute pointers s) (First.layout r n) xs i 0 (n+r) := by
  let t := execute pointers s
  have hm : t.reg 171 = word b (n+r) := by
    change Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)) = _
    rw [h.h₀,h.h₁,add]
  have hp : t.reg 209 = word b (scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))) (Bin.eval .mul (s.mem (word b 0))
      (s.mem (word b 1))) = _
    rw [h.h₀,h.h₁,add,mul,add,add]; rfl
  have hw : t.reg 172 = word b (scratch r n+(n+r)) := by
    change Bin.eval .add (t.reg 209) (t.reg 171) = _
    rw [hm,hp,add]
  have hf : t.reg 173 = word b (scratch r n+(n+r)+(n+r)) := by
    change Bin.eval .add (t.reg 172) (t.reg 171) = _
    rw [hw,hm,add]
  have hk : t.reg 174 = word b (scratch r n+(n+r)+(n+r)+(n+r)) := by
    change Bin.eval .add (t.reg 173) (t.reg 171) = _
    rw [hf,hm,add]
  refine ⟨⟨hm,hw,hf,hk,hp,h.digit,rfl,rfl,rfl⟩,?_,?_,fun _ _ _ _ => rfl⟩
  · intro j hj; omega
  · intro j _ hj
    have z := h.items j hj
    exact ⟨z.objective,z.weight,z.matched,z.lp,z.rp,z.valid,z.fitW,z.fitL,z.fitR⟩

theorem room (hs : base r n+10*r < 2^b) :
    Double.Room (First.layout r n) b (n+r) := by
  unfold base at hs
  constructor <;> simp only [First.layout] <;> omega

theorem after (p : Double.Prefix s t (First.layout r n) xs i (n+r) (n+r)) (z : Word b)
    (hz : z.val < (First.layout r n).wt ∨ base r n ≤ z.val) :
    t.mem z = s.mem z := by
  simp only [base,First.layout] at hz
  apply p.frame <;> simp only [First.layout] <;> omega

theorem prior (h : Input s r n i xs L R)
    (p : Double.Prefix s t (First.layout r n) xs i (n+r) (n+r)) (hk : k<r) :
    Transfer.pl t r n k = L k ∧ Transfer.pr t r n k = R k := by
  have hs := h.space
  rw [← (h.lhs k hk).1,← (h.rhs k hk).1]
  unfold Transfer.pl Transfer.pr Transfer.lpos Transfer.rpos
  rw [after p _ (Or.inr (by rw [word_exact (by omega)]; omega)),
    after p _ (Or.inr (by rw [word_exact (by omega)]; omega))]
  exact ⟨rfl,rfl⟩

theorem price (h : Input s r n i xs L R)
    (p : Double.Prefix s t (First.layout r n) xs i (n+r) (n+r)) (hk : k<r) :
    Transfer.lhsKey t r n k = ⟨(xs (L k)).left,0⟩ ∧
    Transfer.rhsKey t r n k = ⟨(xs (R k)).right,0⟩ := by
  have hl := (p.done (L k) (h.lhs _ hk).2).left.price
  have hr := (p.done (R k) (h.rhs _ hk).2).right.price
  unfold Transfer.lhsKey Transfer.rhsKey Transfer.srcL Transfer.srcR
  rw [(prior h p hk).1,(prior h p hk).2,hl,hr]
  exact ⟨rfl,rfl⟩

theorem output (h : Input s r n i xs L R)
    (p : Double.Prefix s t (First.layout r n) xs i (n+r) (n+r))
    (v : Transfer.Prefix t u r n r) : Output s u r n i xs L R := by
  refine ⟨?_,?_,fun k hk => (v.done _ hk).lhs,fun k hk => (v.done _ hk).rhs,?_,?_⟩
  · intro z hz
    have hw : (First.layout r n).wt ≤ base r n := by simp only [base, First.layout]; omega
    exact (v.frame z (by omega)).trans (after p z (by omega))
  · intro j hj
    have m := p.done j hj
    have hs := h.space
    have hh (x : ℕ) (hx : x < base r n) : u.mem (word b x) = t.mem (word b x) :=
      v.frame _ (Or.inl (by rw [word_exact (by omega)]; exact hx))
    refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,m.valid,m.fitW⟩
    all_goals rw [hh _ (by simp only [First.layout,base]; omega)]
    · exact m.weight
    · exact m.matched
    · exact m.left.price
    · exact m.left.priority
    · exact m.left.distance
    · exact m.left.edited
    · exact m.right.price
    · exact m.right.priority
    · exact m.right.distance
    · exact m.right.edited
  · intro k hk
    rw [← (price h p hk).1]
    exact (v.done _ hk).left
  · intro k hk
    rw [← (price h p hk).2]
    exact (v.done _ hk).right

theorem execution (h : Input s r n i xs L R) :
    ∃ t, Exec code s (clocks r n-1) t ∧ Output s t r n i xs L R := by
  obtain ⟨t,he,p⟩ := Double.scan (prepare h) (room h.space) h.bits h.bit (Nat.zero_add _)
  have hb : Transfer.Bounded t r n := by
    intro k hk
    rw [(prior h p hk).1,(prior h p hk).2]
    exact ⟨(h.lhs _ hk).2,(h.rhs _ hk).2⟩
  have hs := (Slots.space h.space).2
  have hl : 1 < (First.layout r n).wt := by simp only [First.layout,scratch,right,left]; omega
  have h₀ : t.mem (word b 0) = word b r := by
    rw [after p _ (Or.inl (by rw [word_exact (by omega)]; omega)), h.h₀]
  have h₁ : t.mem (word b 1) = word b n := by
    rw [after p _ (Or.inl (by rw [word_exact (by omega)]; omega)), h.h₁]
  obtain ⟨u,ht,v⟩ := Transfer.execution hb h₀ h₁ h.space
  rw [show clocks r n-1=17+((46*(n+r)+1)+(35*r+27)) by unfold clocks; omega]
  exact ⟨u,Exec.seq (block_exec pointers _) (Exec.seq he ht), output h p v⟩

theorem compiled (h : Input s r n i xs L R) (text : code.span < 2^b) :
    ∃ t, run (compile code) (clocks r n) (word b 0) s = some t ∧ Output s t r n i xs L R := by
  obtain ⟨t,he,w⟩ := execution h
  have hr := he.run_compile text
  rw [Nat.sub_add_cancel (by unfold clocks; omega)] at hr
  exact ⟨t,hr,w⟩

end WMI.Cost.Reset


import WMI.CostFull

/-!
# Actual strided read of one pair of represented columns

Two source columns laid out row-major with arbitrary common stride are
copied to a contiguous destination in interleaved row order. No row
data or buffer is allocated by an oracle. The code includes its loop
tests and jumps, and allows zero rows.
-/
namespace WMI.Cost.ColumnCopy
open WMI.RAM
variable {b r N p L R i k : ℕ} {s t start : State b}

def body : List Op :=
  [.load 108 102, .load 109 103, .store 104 108, .alu .add 107 104 106, .store 107 109,
   .alu .add 104 107 106, .alu .add 102 102 105, .alu .add 103 103 105, .alu .sub 101 101 106]
def code := Cmd.loop 101 (block body)

structure Prefix (start s : State b) (r N p L R i : ℕ) : Prop where
  rem : s.reg 101 = word b (r-i)
  left : s.reg 102 = word b (L+i*N)
  right : s.reg 103 = word b (R+i*N)
  dst : s.reg 104 = word b (p+2*i)
  stride : s.reg 105 = word b N
  one : s.reg 106 = word b 1
  done : ∀ j < i, s.mem (word b (p+2*j)) = start.mem (word b (L+j*N)) ∧
    s.mem (word b (p+2*j+1)) = start.mem (word b (R+j*N))
  frame : ∀ z : Word b, z.val < p ∨ p+2*i ≤ z.val → s.mem z = start.mem z

structure Input (s : State b) (r N p L R : ℕ) : Prop where
  rem : s.reg 101 = word b r
  left : s.reg 102 = word b L
  right : s.reg 103 = word b R
  dst : s.reg 104 = word b p
  stride : s.reg 105 = word b N
  one : s.reg 106 = word b 1

structure Space (b r N p L R : ℕ) : Prop where
  left : L+r*N ≤ p
  right : R+r*N ≤ p
  endFit : p+2*r < 2^b

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

theorem store (h : Prefix start s r N p L R i) (z : Word b) :
    (execute body s).mem z =
      if z = word b (p+2*i+1) then s.mem (word b (R+i*N)) else
      if z = word b (p+2*i) then s.mem (word b (L+i*N)) else s.mem z := by
  change (if z = Bin.eval .add (s.reg 104) (s.reg 106) then s.mem (s.reg 103) else
    if z = s.reg 104 then s.mem (s.reg 102) else s.mem z) = _
  rw [h.dst,h.one,add,h.left,h.right]

theorem one (h : Prefix start s r N p L R i) (room : Space b r N p L R)
    (hi : i < r) (hN : 0 < N) : Prefix start (execute body s) r N p L R (i+1) := by
  obtain ⟨hl,hr,he⟩ := room
  have hmul : (i+1)*N ≤ r*N := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have ha : L+i*N < p := by omega
  have hb : R+i*N < p := by omega
  have hp : p+2*i+1 < 2^b := by omega
  have f₀ (z : ℕ) (h₀ : z < 2^b) (h₁ : z≠p+2*i) (h₂ : z≠p+2*i+1) :
      (execute body s).mem (word b z) = s.mem (word b z) := by
    rw [store h]
    simp (disch := omega) only [Fin.ext_iff,word_exact, ite_eq_right]
  have f₁ : (execute body s).mem (word b (p+2*i)) = start.mem (word b (L+i*N)) := by
    rw [store h]
    have hn : word b (p+2*i) ≠ word b (p+2*i+1) := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [word_exact (by omega),word_exact hp] at hv
      omega
    rw [ite_eq_right hn,ite_eq_left rfl]
    exact h.frame _ (Or.inl (by rw [word_exact (by omega)]; omega))
  have f₂ : (execute body s).mem (word b (p+2*i+1)) = start.mem (word b (R+i*N)) := by
    rw [store h]
    simp only [ite_true]
    exact h.frame _ (Or.inl (by rw [word_exact (by omega)]; omega))
  refine ⟨?_,?_,?_,?_,h.stride,h.one,?_,?_⟩
  · change Bin.eval .sub (s.reg 101) (s.reg 106) = _
    rw [h.one]
    have hc : (s.reg 101).val = r-i-1+1 := by
      rw [h.rem, word_exact (by omega)]
      omega
    apply Fin.ext
    rw [Digit.dec hc, word_exact (by omega)]
    omega
  · change Bin.eval .add (s.reg 102) (s.reg 105) = _
    rw [h.left,h.stride,add,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  · change Bin.eval .add (s.reg 103) (s.reg 105) = _
    rw [h.right,h.stride,add,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  · change Bin.eval .add (Bin.eval .add (s.reg 104) (s.reg 106)) (s.reg 106) = _
    rw [h.dst,h.one,add,add]
    congr 1
  · intro j hj
    by_cases hj' : j=i
    · subst j; exact ⟨f₁,f₂⟩
    rw [f₀ _ (by omega) (by omega) (by omega),f₀ _ (by omega) (by omega) (by omega)]
    exact h.done j (by omega)
  · intro z hz
    have f := f₀ z.val z.isLt (by omega) (by omega)
    rw [word_round] at f
    exact f.trans (h.frame z (by omega))

theorem scan (h : Prefix start s r N p L R i) (room : Space b r N p L R)
    (hN : 0 < N) (hk : i+k=r) :
    ∃ t, Exec code s (11*k+1) t ∧ Prefix start t r N p L R r := by
  induction k generalizing i s with
  | zero =>
    have he : i=r := by omega
    subst i
    have hz : s.reg 101 = word b 0 := by rw [h.rem,Nat.sub_self]
    exact ⟨s, Exec.stop hz,h⟩
  | succ k ih =>
    have ht := room.endFit
    have hn : s.reg 101 ≠ word b 0 := by
      intro he
      have hv := congrArg Fin.val he
      rw [h.rem,word_exact (by omega),word_val,Nat.zero_mod] at hv
      omega
    obtain ⟨u, hu, hh⟩ := ih (one h room (by omega) hN) (by omega)
    rw [show 11*(k+1)+1 = 1+9+1+(11*k+1) by omega]
    exact ⟨u,Exec.more hn (block_exec body s) hu,hh⟩

theorem execution (h : Input s r N p L R) (room : Space b r N p L R) (hN : 0 < N) :
    ∃ t, Exec code s (11*r+1) t ∧ Prefix s t r N p L R r := by
  have h₀ : Prefix s s r N p L R 0 := by
    refine ⟨?_,?_,?_,h.dst,h.stride,h.one,?_,fun _ _ => rfl⟩
    · simpa only [Nat.sub_zero] using h.rem
    · simpa only [Nat.zero_mul,Nat.add_zero] using h.left
    · simpa only [Nat.zero_mul,Nat.add_zero] using h.right
    · intro j hj;omega
  exact scan h₀ room hN (Nat.zero_add _)

end WMI.Cost.ColumnCopy


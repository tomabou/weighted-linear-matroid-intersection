import WMI.CostMerge

/-! Counted-list entry point of the actual merge. Only the target range
[dst,dst+1+leftLength+rightLength) is written. Inputs may be read again
after the merge, including both headers. The length is read from RAM,
not supplied as a register or as a proof-time loop count. -/
namespace WMI.Cost.Merge
open WMI.RAM

variable {b l r d : ℕ} {s t : State b} {xs ys : List ℕ}

def Counted (s : State b) (p : ℕ) (xs : List ℕ) : Prop :=
  s.mem (word b p) = word b xs.length ∧ Tape s (p+1) xs

structure CountedRoom (b l r d m n : ℕ) : Prop where
  inputs : Apart l (m+1) r (n+1)
  left : Apart l (m+1) d (m+n+1)
  right : Apart r (n+1) d (m+n+1)
  leftFit : l+1+m < 2^b
  rightFit : r+1+n < 2^b
  dstFit : d+1+m+n < 2^b
  one : 1 < 2^b

theorem CountedRoom.room (a : CountedRoom b l r d m n) :
    Room b (l+1) (r+1) (d+1) m n where
  inputs := by have := a.inputs;unfold Apart at *;omega
  left := by have := a.left;unfold Apart at *;omega
  right := by have := a.right;unfold Apart at *;omega
  leftFit := a.leftFit
  rightFit := a.rightFit
  dstFit := a.dstFit
  one := a.one

structure CountedInput (s : State b) (l r d : ℕ) (xs ys : List ℕ) : Prop where
  srcL : s.reg 174 = word b l
  srcR : s.reg 175 = word b r
  dst : s.reg 176 = word b d
  left : Counted s l xs
  right : Counted s r ys

def setup : List Op :=
  [.lit 186 1,.load 183 174,.load 184 175,.alu .add 185 183 184,.store 176 185,
   .alu .add 180 174 186,.alu .add 181 175 186,.alu .add 182 176 186]

def code := Cmd.seq (block setup) loop

private theorem addW (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

theorem setup_exact (h : CountedInput s l r d xs ys)
    (a : CountedRoom b l r d xs.length ys.length) :
    let v := execute setup s
    Ready v (l+1) (r+1) (d+1) xs.length ys.length ∧
      Tape v (l+1) xs ∧ Tape v (r+1) ys ∧
      v.mem (word b d) = word b (xs.length+ys.length) ∧ Frame s v d 1 := by
  intro v
  have hreadL : s.mem (s.reg 174) = word b xs.length := by rw [h.srcL];exact h.left.1
  have hreadR : s.mem (s.reg 175) = word b ys.length := by rw [h.srcR];exact h.right.1
  have hsum : Bin.eval .add (s.mem (s.reg 174)) (s.mem (s.reg 175)) =
      word b (xs.length+ys.length) := by rw [hreadL,hreadR,addW]
  have vmem : v.mem = (s.write (s.reg 176)
      (Bin.eval .add (s.mem (s.reg 174)) (s.mem (s.reg 175)))).mem := rfl
  have one : Frame s v d 1 := by
    intro z hz
    rw [vmem,h.dst,State.write_ne _ _]
    intro hh
    have hf := a.dstFit
    rw [hh,word_exact (by omega)] at hz
    omega
  refine ⟨⟨?_,?_,?_,hreadL,hreadR,hsum,rfl⟩,?_,?_,?_,one⟩
  · change Bin.eval .add (s.reg 174) (word b 1) = _
    rw [h.srcL,addW]
  · change Bin.eval .add (s.reg 175) (word b 1) = _
    rw [h.srcR,addW]
  · change Bin.eval .add (s.reg 176) (word b 1) = _
    rw [h.dst,addW]
  · exact h.left.2.frame one a.leftFit (by have := a.left;unfold Apart at *;omega)
  · exact h.right.2.frame one a.rightFit (by have := a.right;unfold Apart at *;omega)
  · rw [vmem,h.dst,State.write_eq,hsum]

theorem sorted_perm (xs ys : List ℕ) : (sorted xs ys).Perm (xs++ys) :=
  List.merge_perm_append cmp

theorem sorted_length : (sorted xs ys).length = xs.length+ys.length := by
  rw [(sorted_perm xs ys).length_eq,List.length_append]

theorem counted_exec (h : CountedInput s l r d xs ys)
    (a : CountedRoom b l r d xs.length ys.length)
    (lf : ∀ x ∈ xs, x<2^b) (rf : ∀ y ∈ ys, y<2^b) :
    ∃ t k, Exec code s k t ∧ k ≤ 17*(xs.length+ys.length)+9 ∧
      Counted t d (sorted xs ys) ∧ Frame s t d (xs.length+ys.length+1) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := setup_exact h a
  obtain ⟨t,k,ht,hk,hout,hf⟩ := loop_exec h₀ h₁ h₂ a.room lf rf
  refine ⟨t,_,Exec.seq (block_exec setup s) ht,by simp [setup];omega,⟨?_,hout⟩,?_⟩
  · have hb := a.dstFit
    rw [sorted_length,hf _ (.inl (by rw [word_exact (by omega)];omega)),h₃]
  · intro z hz
    exact (hf z (by omega)).trans (h₄ z (by omega))

theorem sorted_mem {a : ℕ} : a ∈ sorted xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  rw [(sorted_perm xs ys).mem_iff,List.mem_append]

theorem sorted_mono (L : xs.Pairwise (· ≤ ·)) (R : ys.Pairwise (· ≤ ·)) :
    (sorted xs ys).Pairwise (· ≤ ·) := by
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c h₁ h₂
    simp [cmp] at *
    omega
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    simp [cmp,le_total]
  exact (List.pairwise_merge trans total xs ys (L.imp (by simp [cmp]))
    (R.imp (by simp [cmp]))).imp (by simp [cmp])

theorem sorted_union (L : xs.Pairwise (· < ·)) (R : ys.Pairwise (· < ·))
    (h : List.Disjoint xs ys) :
    (sorted xs ys).Pairwise (· < ·) := by
  apply List.Pairwise.imp₂ (R:= (· ≤ ·)) (S:=(· ≠ ·))
  · intro a b h₁ h₂
    omega
  · exact sorted_mono (L.imp Nat.le_of_lt) (R.imp Nat.le_of_lt)
  · apply (sorted_perm xs ys).nodup_iff.mpr
    exact List.nodup_append.mpr ⟨L.imp Nat.ne_of_lt,R.imp Nat.ne_of_lt,
      fun a ha _ hb he => List.disjoint_left.mp h ha (he ▸ hb)⟩

/-- Integration entry point: the charged concrete program returns one
strictly increasing tape representing exactly the union. -/
theorem counted_union (h : CountedInput s l r d xs ys)
    (a : CountedRoom b l r d xs.length ys.length)
    (lf : ∀ x ∈ xs, x<2^b) (rf : ∀ y ∈ ys, y<2^b)
    (L : xs.Pairwise (· < ·)) (R : ys.Pairwise (· < ·)) (H : List.Disjoint xs ys) :
    ∃ t k zs, Exec code s k t ∧ k ≤ 17*(xs.length+ys.length)+9 ∧
      Counted t d zs ∧ Frame s t d (xs.length+ys.length+1) ∧
      zs.Pairwise (· < ·) ∧ (∀ z, z ∈ zs ↔ z ∈ xs ∨ z ∈ ys) ∧ zs.length = xs.length+ys.length := by
  obtain ⟨t,k,h₁,h₂,h₃,h₄⟩ := counted_exec h a lf rf
  exact ⟨t,k,sorted xs ys,h₁,h₂,h₃,h₄,sorted_union L R H,fun _ => sorted_mem,sorted_length⟩

end WMI.Cost.Merge


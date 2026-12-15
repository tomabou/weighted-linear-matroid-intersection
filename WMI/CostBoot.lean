import WMI.CostSlots

/-!
# Initial scale: the compiled program and its semantic image

A fixed instruction sequence from the raw contracted input initializes all
ordinary and singleton endpoints, current weights and flags, and the two
bases. Both initial dictionaries are views of the original matrices with
implicit identity columns, not materialized matrix copies. The logical
views are [D | I | I], with the *last* I basic. The right copy in slot i
has the label m+i, not the old matched permanent label in that slot.
-/

namespace WMI.Cost.Boot

open WMI.RAM WMI.Contract WMI.Cold
noncomputable section

variable {F : Type} {q b r n d : ℕ} {a : Problem F r n} {e : F → Fin q} {s t : State b}

def code (d : ℕ) : Cmd := .seq (First.code d) Slots.code
def clocks (r n d : ℕ) := First.clocks r n d + (26*r+24)

def endpoints (a : Problem F r n) (d : ℕ) :=
  Double.endpoints (First.datum a d) 0 (n+r) ++ Slots.endpoints r

theorem endpoints_length (a : Problem F r n) (d : ℕ) :
    (endpoints a d).length = 2*(n+2*r) := by
  rw [endpoints,List.length_append,Double.endpoints_length,Slots.endpoints_length]
  omega

theorem clocks_bound (hr : 0<r) (hn : r ≤ n) (d : ℕ) :
    clocks r n d ≤ (17*d+250)*n := by
  have h := First.clocks_bound hr hn d
  unfold clocks
  nlinarith

structure Raw (s : State b) (e : F → Fin q) (a : Problem F r n) (d : ℕ) : Prop where
  frame : ∀ z : Word b, z.val < scratch r n → s.mem z = (Contract.initial (inputWords e a)).mem z
  obj : ∀ j<n+r, (s.mem (word b (scratch r n+j))).val = encodeInt (First.datum a d j).x
  ordinary : ∀ j<n+r, Double.Output s (First.layout r n) (First.top r n d).log2 j (First.datum a d j)
  slots : ∀ i<r, Slots.Slot s r n i
  tape : Adjust.Tape s (First.layout r n).key (endpoints a d)

theorem side_space (hr : 0<r) (hn : r ≤ n) (hs : scratch r n+(n+2)^(d+6) < 2^b) :
    Slots.base r n + 10*r < 2^b := by
  have h1 : n+r ≤ (n+2)^2 := by nlinarith
  have h2 : 21 ≤ (n+2)^4 := (by decide : 21 ≤ 3^4).trans (Nat.pow_le_pow_left (by omega) _)
  have h3 := Nat.mul_le_mul h2 h1
  rw [← Nat.pow_add] at h3
  have h4 := h3.trans (Nat.pow_le_pow_right (by omega) (by omega : 4+2 ≤ d+6))
  unfold Slots.base
  omega

theorem keep {j : ℕ} (h : Double.Output s (First.layout r n) (First.top r n d).log2 j
    (First.datum a d j)) (hs : Slots.base r n+10*r < 2^b)
    (hf : ∀ z : Word b, z.val < Slots.base r n → t.mem z = s.mem z) (hj : j<n+r) :
    Double.Output t (First.layout r n) (First.top r n d).log2 j (First.datum a d j) := by
  have hh (x : ℕ) (hx : x < Slots.base r n) : t.mem (word b x) = s.mem (word b x) :=
    hf _ (by rw [word_exact (by omega)]; exact hx)
  refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,h.valid,h.fitW⟩
  all_goals rw [hh _ (by simp only [First.layout, Slots.base]; omega)]
  · exact h.weight
  · exact h.matched
  · exact h.left.price
  · exact h.left.priority
  · exact h.left.distance
  · exact h.left.edited
  · exact h.right.price
  · exact h.right.priority
  · exact h.right.distance
  · exact h.right.edited

theorem execution (e : F → Fin q) (hr : 0<r) (hn : r≤n)
    (hw : ∀ j, (a.weight j).natAbs ≤ (n+2)^d)
    (hs : scratch r n+(n+2)^(d+6) < 2^b) (hv : ∀ x ∈ inputWords e a, x < 2^b) :
    ∃ t, Exec (code d) (Contract.initial (b := b) (inputWords e a)) (clocks r n d-1) t ∧
      Raw t e a d := by
  have cap := First.capacity hr hn hw hs hv
  obtain ⟨s,he,ho,hf,hg⟩ := First.execution e hr hw cap
  have room := side_space hr hn hs
  have hheader : 1 < scratch r n := by unfold scratch right left; omega
  have h₀ : s.mem (word b 0) = word b r := by
    rw [hf _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(header e a).1]
    rfl
  have h₁ : s.mem (word b 1) = word b n := by
    rw [hf _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 1 < 2^b),(header e a).2]
    rfl
  obtain ⟨t,ht,hp⟩ := Slots.execution h₀ h₁ room
  have hc : clocks r n d - 1 = First.clocks r n d - 1 + (26*r+24) := by
    unfold clocks First.clocks; omega
  have hkeep := fun j (hj : j<n+r) => keep (ho j hj) room hp.frame hj
  rw [hc]
  refine ⟨t,Exec.seq he ht,?_,?_,hkeep,hp.done,?_⟩
  · intro z hz
    exact (hp.frame z (by unfold Slots.base; omega)).trans (hf z hz)
  · intro j hj
    have := cap.prepare.space
    rw [hp.frame _ (by rw [word_exact (by omega)]; unfold Slots.base; omega),hg _ hj]
  · apply Slots.append_tape (Double.tape hkeep (Nat.zero_add _))
    rw [Double.endpoints_length,
      show (First.layout r n).key+8*0+4*(2*(n+r)) = Slots.base r n+8*0 by
        simp only [First.layout,Slots.base]; omega]
    exact Slots.tape hp.done (Nat.zero_add _)

variable [Field F]

/-- Label conventions: original 0…n−1, permanent dummies n…n+r−1,
temporary singletons m…m+r−1. -/
def idx : (Fin n ⊕ Fin r) ⊕ Fin r → ℕ
  | .inl e => Prepare.idx e
  | .inr i => n+r+i.val

theorem idx_lt (u : (Fin n ⊕ Fin r) ⊕ Fin r) : idx u < n+2*r := by
  rcases u with (u|u)|u <;> simp only [idx,Prepare.idx] <;> omega

theorem idx_injective : Function.Injective (idx (r:=r) (n:=n)) := by
  rintro ((i|i)|i) ((j|j)|j) hi
  all_goals simp only [idx,Prepare.idx] at hi
  all_goals first | omega | (simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]; omega)

/-- A logical view of the two input matrices, requiring no third copy
of the input in memory. The two identity blocks are represented by index
tests. They are not stored as field-valued words. -/
def view (s : State b) (e : F → Fin q) (p : ℕ) (i : Fin r) :
    (Fin n ⊕ Fin r) ⊕ Fin r → ℕ
  | .inl (.inl j) => (s.mem (word b (p+cell i j))).val
  | .inl (.inr j) | .inr j => (e (if i = j then 1 else 0)).val

theorem Raw.matrix (h : Raw s e a d) (hf : scratch r n < 2^b) (hq : q ≤ 2^b) (i : Fin r)
    (j : (Fin n ⊕ Fin r) ⊕ Fin r) :
    view s e (left n) i j = (e (GX.pad (GX.pad a.left) i j)).val ∧
    view s e (right r n) i j = (e (GX.pad (GX.pad a.right) i j)).val := by
  rcases j with (j|j)|j
  · have hcell := cell_lt i j
    have hl : left n + cell i j < scratch r n := by unfold scratch right; omega
    have hr : right r n + cell i j < scratch r n := by unfold scratch; omega
    simp only [view,h.frame _ (by rw [word_exact (hl.trans hf)]; exact hl),
      h.frame _ (by rw [word_exact (hr.trans hf)]; exact hr),
      Contract.initial,State.start,word_exact (hl.trans hf),word_exact (hr.trans hf),
      left_cell e a i j,right_cell e a i j,Option.getD_some]
    exact ⟨word_exact ((e _).isLt.trans_le hq),word_exact ((e _).isLt.trans_le hq)⟩
  · simp [view,GX.pad,Matrix.one_apply]
  · simp [view,GX.pad,Matrix.one_apply]

def first (ha : a.admissible d) :=
  Trace.round (i := (First.top r n d).log2) (Trace.start ha)

private theorem next_mpr {w z : Fin n ⊕ Fin r → ℤ} (h : w = z)
    (m : GX.Perfect (GX.pad a.left) (GX.pad a.right) z)
    (u : Fin n ⊕ Fin r → ℤ) (hu : ∀ x, -1 ≤ u x ∧ u x ≤ 1) :
    ((congrArg (GX.Perfect (GX.pad a.left) (GX.pad a.right)) h).mpr m).next u hu =
      m.next u hu := by
  cases h
  rfl

theorem first_eq (ha : a.admissible d) :
    first ha = (GX.Perfect.start a.left a.right).next (Trace.bit a d (First.top r n d).log2)
      (fun _ => signedBit_range _ _) := by
  exact next_mpr (Trace.goal_initial ha) (GX.Perfect.start a.left a.right)
    (Trace.bit a d (First.top r n d).log2) (fun _ => signedBit_range _ _)

/-- The physical facts actually consumed by the scale initializer.
In particular the right-hand slot label and negative dual convention
are stated against the right-hand dictionary and the permuted old basis. -/
structure Image (s : State b) (e : F → Fin q) (a : Problem F r n) (d : ℕ)
    (c : GX.Scale (GX.pad a.left) (GX.pad a.right)) : Prop where
  raw : Raw s e a d
  initial : GX.Prices c c.initial (GX.doubled c.u c.q) (GX.doubled c.v (c.q ∘ c.π)) 0
  deficit : c.initial.deficit = r
  basis : ∀ i : Fin r,
    (s.mem (word b (Slots.base r n+8*r+i.val))).val = idx (c.initial.b₀ i) ∧
    (s.mem (word b (Slots.base r n+8*r+r+i.val))).val = idx (c.initial.b₁ i)
  matrix : ∀ (i : Fin r) (j : (Fin n ⊕ Fin r) ⊕ Fin r),
    view s e (left n) i j = (e (c.initial.A₀ i j)).val ∧
    view s e (right r n) i j = (e (c.initial.A₁ i j)).val
  weights : ∀ j : Fin n ⊕ Fin r,
    (s.mem (word b ((First.layout r n).obj + Prepare.idx j))).val = encodeInt (Prepare.padded a d j) ∧
    Signed.dec (s.mem (word b ((First.layout r n).wt + Prepare.idx j))) = c.w j ∧
    s.mem (word b ((First.layout r n).flag + Prepare.idx j)) = word b 0
  keys : ∀ j : (Fin n ⊕ Fin r) ⊕ Fin r,
    Adjust.At s ((First.layout r n).key+8*idx j) ⟨⟨GX.doubled c.u c.q j,1,false⟩,0⟩ ∧
    Adjust.At s ((First.layout r n).key+8*idx j+4) ⟨⟨-GX.doubled c.v (c.q ∘ c.π) j,0,false⟩,0⟩

theorem image (ha : a.admissible d) (h : Raw s e a d)
    (hf : scratch r n < 2^b) (hq : q ≤ 2^b) : Image s e a d (first ha) := by
  have hj (j : Fin n ⊕ Fin r) : Prepare.idx j < n+r := by
    cases j <;> simp only [Prepare.idx] <;> omega
  refine ⟨h,(first ha).initial_prices,(first ha).initial_deficit,?_,?_,?_,?_⟩
  · intro i
    have hs := h.slots i.val i.isLt
    exact ⟨hs.lhs,hs.rhs⟩
  · intro i j
    rw [first_eq]
    exact h.matrix hf hq i j
  · intro j
    have ho := h.ordinary _ (hj j)
    have hg := h.obj _ (hj j)
    rw [First.datum_value] at hg
    refine ⟨hg,?_,ho.matched⟩
    rw [ho.weight,Signed.exact_decode ho.fitW,First.datum_value]
    exact (congrFun (Trace.round_goal (i := (First.top r n d).log2) (Trace.start ha)) j).symm
  · intro j
    rw [first_eq]
    cases j with
    | inl j =>
      have ho := h.ordinary _ (hj j)
      exact ⟨ho.left,ho.right⟩
    | inr i =>
      have hs := h.slots i.val i.isLt
      have hp : (First.layout r n).key+8*idx (.inr i : (Fin n ⊕ Fin r) ⊕ Fin r) =
          Slots.base r n+8*i.val := by
        simp only [idx,First.layout,Slots.base]; omega
      rw [hp]
      exact ⟨hs.left,hs.right⟩

/-- This theorem is unconditional on admissible inputs, but only boots
the initial scale. It is not an optimizer. The clock includes halt. -/
theorem cold (e : F → Fin q) (ha : a.admissible d) :
    let p := compile (code d)
    let b := wordBits (factor p q d (d+6)) n
    let data := inputWords e a
    legalCode b p ∧ data.length < 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
    clocks r n d ≤ (17*d+250)*n ∧
    ∃ t : State b, run p (clocks r n d) (word b 0) (Contract.initial data) = some t ∧
      Image t e a d (first ha) := by
  intro p b data
  obtain ⟨legal,len,space,value,hq⟩ := uniform e a p d (d+6) ha.2.1 ha.2.2.1
  obtain ⟨t,he,h⟩ := execution e ha.1 ha.2.1 ha.2.2.1 space value
  have hspan : (code d).span < 2^b := by
    have hl := legal.1
    unfold p at hl
    rw [compile_length] at hl
    exact Nat.lt_of_succ_lt hl
  have hs := (Nat.le_add_right _ _).trans_lt space
  have hdata : data.length < 2^b := by
    unfold data
    rw [len]
    exact hs
  refine ⟨legal,hdata,value,clocks_bound ha.1 ha.2.1 d,t,?_,image ha h hs hq.le⟩
  have hc := he.run_compile hspan
  rw [Nat.sub_add_cancel (by unfold clocks; omega)] at hc
  exact hc

end
end WMI.Cost.Boot


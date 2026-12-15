import WMI.CostReset

/-!
# New-scale RAM transition from a represented perfect matching

The flat program for Double depends on neither the mathematical matching
nor either permutation. This file interprets the physical pre- and
postconditions in terms of the very same dependent Match and round as
the cost chain. Matrix-grid conversion, bit-loop control and construction
of a represented perfect matching from the preceding search are separate.
-/

namespace WMI.Cost.Link
open WMI.RAM WMI.Contract WMI.Cold
noncomputable section

variable {F : Type} [Field F] {b r n d i : ℕ} {a : Problem F r n}
variable {s t : State b} {m : Trace.Match a d (i+1)}

def leftSlot (m : Trace.Match a d (i+1)) (k : ℕ) :=
  if h : k<r then Prepare.idx (m.b ⟨k,h⟩) else 0
def rightSlot (m : Trace.Match a d (i+1)) (k : ℕ) :=
  if h : k<r then Prepare.idx (m.b (m.π ⟨k,h⟩)) else 0

theorem label_lt (j : Fin n ⊕ Fin r) : Prepare.idx j < n+r := by
  cases j <;> simp only [Prepare.idx] <;> omega

theorem label_exists {z : ℕ} (hz : z<n+r) : ∃ j : Fin n ⊕ Fin r, Prepare.idx j = z := by
  by_cases h : z<n
  · exact ⟨.inl ⟨z,h⟩,rfl⟩
  · exact ⟨.inr ⟨z-n,by omega⟩,by simp only [Prepare.idx];omega⟩

theorem unique : Function.Injective (Prepare.idx (r:=r) (n:=n)) := by
  intro j k h
  have he : (.inl j : (Fin n ⊕ Fin r) ⊕ Fin r) = .inl k := Boot.idx_injective h
  exact Sum.inl.inj he

def flag (m : Trace.Match a d (i+1)) (j : Fin n ⊕ Fin r) : Bool := by
  classical
  exact decide (∃ k, m.b k = j)

def pair (m : Trace.Match a d (i+1)) (j : Fin n ⊕ Fin r) : Double.Item :=
  ⟨Prepare.padded a d j,⟨m.u j,if flag m j then 0 else 1,false⟩,
    ⟨-m.v j,if flag m j then 1 else 0,false⟩, flag m j⟩

def xs (m : Trace.Match a d (i+1)) :=
  Function.extend Prepare.idx (pair m) (fun _ => ⟨0,⟨0,1,false⟩,⟨0,0,false⟩,false⟩)

theorem item (m : Trace.Match a d (i+1)) (j : Fin n ⊕ Fin r) :
    xs m (Prepare.idx j) = pair m j := unique.extend_apply _ _ _

theorem valid (m : Trace.Match a d (i+1)) (j : Fin n ⊕ Fin r) :
    GX.PairOK (pair m j).m (signedPrefix (pair m j).x (i+1)) (pair m j).l (pair m j).r := by
  classical
  change GX.PairOK (flag m j) (Trace.goal a d (i+1) j) _ _
  by_cases h : ∃ k, m.b k=j
  · have hf : flag m j = true := decide_eq_true h
    obtain ⟨k,hk⟩ := h
    have hh := m.equal k
    rw [hk] at hh
    simp only [GX.PairOK,pair,hf,ite_true]
    constructor <;> omega
  · have hf : flag m j = false := decide_eq_false h
    have hh := m.lower j
    simp only [GX.PairOK,pair,hf, Bool.false_eq_true,ite_false]
    constructor <;> omega

/-- No hypotheses on output data. The fit clauses are numeric bounds
needed for the signed current and prices in the new scale; these do
not assert that the program writes the intended values. -/
structure Resident (s : State b) (m : Trace.Match a d (i+1)) : Prop where
  h₀ : s.mem (word b 0) = word b r
  h₁ : s.mem (word b 1) = word b n
  digit : (s.reg 210).val = i
  bits : 1 < b
  bit : i < b
  space : Slots.base r n+10*r < 2^b
  obj : ∀ j : Fin n ⊕ Fin r,
    (s.mem (word b ((First.layout r n).obj+Prepare.idx j))).val = encodeInt (Prepare.padded a d j)
  weight : ∀ j : Fin n ⊕ Fin r,
    s.mem (word b ((First.layout r n).wt+Prepare.idx j)) = Signed.enc b (Trace.goal a d (i+1) j)
  matched : ∀ j : Fin n ⊕ Fin r,
    s.mem (word b ((First.layout r n).flag+Prepare.idx j)) = word b (flag m j).toNat
  lp : ∀ j : Fin n ⊕ Fin r,
    s.mem (word b ((First.layout r n).key+8*Prepare.idx j)) = Signed.enc b (m.u j)
  rp : ∀ j : Fin n ⊕ Fin r,
    s.mem (word b ((First.layout r n).key+8*Prepare.idx j+4)) = Signed.enc b (-m.v j)
  lhs : ∀ k : Fin r, Transfer.pl s r n k.val = Prepare.idx (m.b k)
  rhs : ∀ k : Fin r, Transfer.pr s r n k.val = Prepare.idx (m.b (m.π k))
  fitW : ∀ j, Signed.Fits b (Trace.goal a d i j)
  fitL : ∀ j, Signed.Fits b (2*m.u j+1)
  fitR : ∀ j, Signed.Fits b (2*(-m.v j)-1)

theorem input (h : Resident s m) :
    Reset.Input s r n i (xs m) (leftSlot m) (rightSlot m) := by
  refine ⟨h.h₀,h.h₁,h.digit,h.bits,h.bit,h.space,?_,?_,?_⟩
  · intro z hz
    obtain ⟨j,rfl⟩ := label_exists hz
    rw [item]
    exact ⟨h.obj j,h.weight j,h.matched j,h.lp j,h.rp j,valid m j,h.fitW j,h.fitL j,h.fitR j⟩
  · intro k hk
    rw [leftSlot,dite_eq_left hk]
    exact ⟨h.lhs ⟨k,hk⟩,label_lt _⟩
  · intro k hk
    rw [rightSlot,dite_eq_left hk]
    exact ⟨h.rhs ⟨k,hk⟩,label_lt _⟩

structure Fresh (s t : State b) (m : Trace.Match a d (i+1)) : Prop where
  raw : Reset.Output s t r n i (xs m) (leftSlot m) (rightSlot m)
  prices : GX.Prices (Trace.round m) (Trace.round m).initial
    (GX.doubled m.u m.b) (GX.doubled m.v (m.b ∘ m.π)) 0
  deficit : (Trace.round m).initial.deficit = r
  slots : ∀ k : Fin r,
    Transfer.pl t r n k.val = Boot.idx ((Trace.round m).initial.b₀ k) ∧
    Transfer.pr t r n k.val = Boot.idx ((Trace.round m).initial.b₁ k)
  weights : ∀ j : Fin n ⊕ Fin r,
    (t.mem (word b ((First.layout r n).obj + Prepare.idx j))).val = encodeInt (Prepare.padded a d j) ∧
    Signed.dec (t.mem (word b ((First.layout r n).wt + Prepare.idx j))) = (Trace.round m).w j ∧
    t.mem (word b ((First.layout r n).flag + Prepare.idx j)) = word b 0
  keys : ∀ j : (Fin n ⊕ Fin r) ⊕ Fin r,
    Adjust.At t ((First.layout r n).key+8*Boot.idx j) ⟨⟨GX.doubled m.u m.b j,1,false⟩,0⟩ ∧
    Adjust.At t ((First.layout r n).key+8*Boot.idx j+4)
      ⟨⟨-GX.doubled m.v (m.b ∘ m.π) j,0,false⟩,0⟩

theorem neg (x : ℤ) : 2*(-x)-1 = -(2*x+1) := by omega

theorem fresh (h : Resident s m)
    (v : Reset.Output s t r n i (xs m) (leftSlot m) (rightSlot m)) : Fresh s t m := by
  have ho (j : Fin n ⊕ Fin r) :
      Double.Output t (First.layout r n) i (Prepare.idx j) (pair m j) := by
    rw [← item]
    exact v.items _ (label_lt j)
  refine ⟨v,(Trace.round m).initial_prices,(Trace.round m).initial_deficit,?_,?_,?_⟩
  · intro k
    exact ⟨v.lhs k.val k.isLt,v.rhs k.val k.isLt⟩
  · intro j
    have hj := label_lt j
    have hs := h.space
    have hl : (First.layout r n).obj+Prepare.idx j < (First.layout r n).wt := by
      simp only [First.layout];omega
    have hu : (First.layout r n).wt ≤ Slots.base r n := by simp only [Slots.base,First.layout];omega
    refine ⟨?_,?_,(ho j).matched⟩
    · rw [v.frame _ (Or.inl (by rw [word_exact (by omega)];exact hl)),h.obj]
    · rw [(ho j).weight,Signed.exact_decode (ho j).fitW,Trace.round_goal]
      rfl
  · intro j
    cases j with
    | inl j =>
      refine ⟨(ho j).left,?_⟩
      have hr := (ho j).right
      simp only [Double.Item.right,pair,neg] at hr
      exact hr
    | inr k =>
      have hp : (First.layout r n).key+8*Boot.idx (.inr k : (Fin n ⊕ Fin r) ⊕ Fin r) =
          Slots.base r n+8*k.val := by
        simp only [Boot.idx,First.layout,Slots.base]; omega
      rw [hp]
      have hl := v.left k.val k.isLt
      have hr := v.right k.val k.isLt
      rw [leftSlot,dite_eq_left k.isLt,item] at hl
      rw [rightSlot,dite_eq_left k.isLt,item] at hr
      simp only [Double.Item.right,pair,neg] at hr
      exact ⟨hl,hr⟩

theorem execution (h : Resident s m) :
    ∃ t, Exec Reset.code s (Reset.clocks r n-1) t ∧ Fresh s t m := by
  obtain ⟨t,he,v⟩ := Reset.execution (input h)
  exact ⟨t,he,fresh h v⟩

theorem compiled (h : Resident s m) (text : Reset.code.span < 2^b) :
    ∃ t, run (compile Reset.code) (Reset.clocks r n) (word b 0) s = some t ∧ Fresh s t m := by
  obtain ⟨t,he,v⟩ := Reset.compiled (input h) text
  exact ⟨t,he,fresh h v⟩

end
end WMI.Cost.Link


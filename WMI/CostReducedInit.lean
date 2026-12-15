import WMI.CostReducedInitBoot

/-! Algebraic view of the first compact GX scale, linked to the exact
original signed digit. An empty restricted ground set still has the
permanent identity block and separate temporary identity copy. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.TensorPrune WMI.Cost.Trace WMI.Cost.Wide
noncomputable section

variable {F : Type} [Field F] {q b r n d : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def firstScale (a : Problem F r n) (d : ℕ) (keep : Finset (Fin n)) (ha : a.admissible d) :=
  Wide.next (i:=(First.top r n d).log2) (Wide.seed keep ha)

private theorem transport_next {E : Type} {A B : Matrix (Fin r) E F} {w v : E → ℤ}
    (eq : w=v) (m : GX.Perfect A B v) (u : E → ℤ) (hu : ∀ j, -1≤u j ∧ u j≤1) :
    ((congrArg (GX.Perfect A B) eq).mpr m).next u hu = m.next u hu := by
  cases eq
  rfl

theorem first_eq (ha : a.admissible d) :
    firstScale a d keep ha =
      (GX.Perfect.start (restrict a.left keep) (restrict a.right keep)).next
        (Trace.bit a d (First.top r n d).log2 ∘ Wide.embed keep)
        (fun _ => signedBit_range _ _) := by
  have h : Trace.goal a d (lengthBits r n d) ∘ Wide.embed keep = fun _ => 0 := by
    rw [goal_initial ha]
    rfl
  change ((congrArg (GX.Perfect (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep))) h).mpr
      (GX.Perfect.start (restrict a.left keep) (restrict a.right keep))).next
      (Trace.bit a d (First.top r n d).log2 ∘ Wide.embed keep) (fun _ => signedBit_range _ _) = _
  exact transport_next h _ _ _

structure FirstImage (s : State b) (e : F → Fin q) (a : Problem F r n) (d : ℕ)
    (lab : Fin keep.card ≃ Kept keep)
    (c : GX.Scale (GX.pad (restrict a.left keep)) (GX.pad (restrict a.right keep))) : Prop where
  raw : Raw s e a d lab
  initial : GX.Prices c c.initial (GX.doubled c.u c.q) (GX.doubled c.v (c.q ∘ c.π)) 0
  deficit : c.initial.deficit=r
  basis : ∀ j : Fin r,
    Transfer.pl s r keep.card j.val=slot lab (c.initial.b₀ j) ∧
    Transfer.pr s r keep.card j.val=slot lab (c.initial.b₁ j)
  matrix : ∀ (z : Fin r) (j : (Kept keep ⊕ Fin r) ⊕ Fin r),
    Boot.view s e (Cold.left keep.card) z (Sum.map (physical lab) id j)=(e (c.initial.A₀ z j)).val ∧
    Boot.view s e (Cold.right r keep.card) z (Sum.map (physical lab) id j)=(e (c.initial.A₁ z j)).val
  weights : ∀ j : Kept keep ⊕ Fin r,
    (s.mem (word b ((First.layout r keep.card).obj+number lab j))).val =
      encodeInt (Prepare.padded a d (Wide.embed keep j)) ∧
    Signed.dec (s.mem (word b ((First.layout r keep.card).wt+number lab j)))=c.w j ∧
    s.mem (word b ((First.layout r keep.card).flag+number lab j))=word b 0
  keys : ∀ j : (Kept keep ⊕ Fin r) ⊕ Fin r,
    Adjust.At s ((First.layout r keep.card).key+8*slot lab j)
      ⟨⟨GX.doubled c.u c.q j,1,false⟩,0⟩ ∧
    Adjust.At s ((First.layout r keep.card).key+8*slot lab j+4)
      ⟨⟨-GX.doubled c.v (c.q ∘ c.π) j,0,false⟩,0⟩

theorem Raw.image (D : Raw s e a d lab) (ha : a.admissible d) (hq : q≤2^b) :
    FirstImage s e a d lab (firstScale a d keep ha) := by
  let c := firstScale a d keep ha
  refine ⟨D,c.initial_prices,c.initial_deficit,?_,?_,?_,?_⟩
  · intro j
    have K := D.slots j.val j.isLt
    exact ⟨K.lhs,K.rhs⟩
  · intro z j
    rw [first_eq]
    exact D.input.matrices hq z j
  · intro j
    have ho := D.ordinary _ (number_lt (lab:=lab) j)
    have hg := D.input.datum_word (number_lt (lab:=lab) j)
    rw [item_value] at hg
    refine ⟨hg,?_,ho.matched⟩
    rw [ho.weight,Signed.exact_decode ho.fitW,item_value]
    exact (congrFun (Wide.next_goal (Wide.seed keep ha)) j).symm
  · intro j
    rw [first_eq]
    cases j with
    | inl j =>
      have ho := D.ordinary _ (number_lt (lab:=lab) j)
      exact ⟨ho.left,ho.right⟩
    | inr j =>
      have ho := D.slots j.val j.isLt
      have hk : (First.layout r keep.card).key+8*slot lab (.inr j)=Slots.base r keep.card+8*j.val := by
        simp only [slot,Boot.idx,Sum.map_inr,id_eq,First.layout,Slots.base]
        omega
      rw [hk]
      exact ⟨ho.left,ho.right⟩

theorem execute_first (D : Prepared s e a d lab) (ha : a.admissible d)
    (room : Slots.base r keep.card+10*r<2^b) (bits : 1<b) (hq : q≤2^b)
    (weightFit : 2*First.top r n d+1<2^b)
    (digit : (s.reg 210).val=(First.top r n d).log2) :
    ∃ t, Exec boot s (bootTicks r keep.card) t ∧
      FirstImage t e a d lab (firstScale a d keep ha) ∧
      (∀ z : Word b, z.val<scratch r keep.card+keep.card+r ∨
        Slots.base r keep.card+10*r≤z.val → t.mem z=s.mem z) ∧
      (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨t,E,H,F,R⟩ := execution D ha room bits weightFit digit
  exact ⟨t,E,H.image ha hq,F,R⟩

end
end WMI.Cost.WideOuter.Reduced


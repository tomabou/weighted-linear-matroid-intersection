import WMI.CostReducedInitData

/-! Read the genuinely resident compact matching for the next digit.
The code is the shared in-place Reset, but its semantic label numbers
are those of this actual retained profile and its objectives still use
the original input size. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Trace WMI.Cost.Wide
open WMI.Packed
noncomputable section

variable {F : Type} [Field F] {b q r n d i : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d (i+1)}

omit [Field F] in
theorem number_exists {j : ℕ} (h : j<keep.card+r) : ∃ x : Kept keep ⊕ Fin r, number lab x=j := by
  obtain ⟨x,H⟩ := Link.label_exists (n:=keep.card) (r:=r) h
  cases x with
  | inl x => exact ⟨.inl (lab x),by simpa [number,physical] using H⟩
  | inr x => exact ⟨.inr x,H⟩

omit [Field F] in
theorem number_injective : Function.Injective (number (r:=r) lab) := by
  intro x y h
  have hx : physical lab x=physical lab y := Link.unique h
  have E (z : Kept keep ⊕ Fin r) : Sum.map lab id (physical lab z)=z := by
    cases z <;> simp [physical]
  rw [← E x,← E y,hx]

def flag (m : Current a keep d (i+1)) (j : Kept keep ⊕ Fin r) : Bool := by
  classical
  exact decide (∃ k, m.b k=j)

def pair (m : Current a keep d (i+1)) (j : Kept keep ⊕ Fin r) : Double.Item :=
  ⟨Prepare.padded a d (Wide.embed keep j),
    ⟨m.u j,if flag m j then 0 else 1,false⟩,
    ⟨-m.v j,if flag m j then 1 else 0,false⟩,flag m j⟩

def items (m : Current a keep d (i+1)) (lab : Fin keep.card ≃ Kept keep) :=
  Function.extend (number (r:=r) lab) (pair m) (fun _ => ⟨0,⟨0,1,false⟩,⟨0,0,false⟩,false⟩)

def lhs (m : Current a keep d (i+1)) (lab : Fin keep.card ≃ Kept keep) (z : ℕ) :=
  if hz : z<r then number lab (m.b ⟨z,hz⟩) else 0

def rhs (m : Current a keep d (i+1)) (lab : Fin keep.card ≃ Kept keep) (z : ℕ) :=
  if hz : z<r then number lab (m.b (m.π ⟨z,hz⟩)) else 0

theorem at_number (m : Current a keep d (i+1)) (j : Kept keep ⊕ Fin r) :
    items m lab (number lab j)=pair m j := number_injective.extend_apply _ _ _

theorem valid_pair (m : Current a keep d (i+1)) (j : Kept keep ⊕ Fin r) :
    GX.PairOK (pair m j).m (signedPrefix (pair m j).x (i+1)) (pair m j).l (pair m j).r := by
  classical
  change GX.PairOK (flag m j) ((Trace.goal a d (i+1) ∘ Wide.embed keep) j) _ _
  by_cases h : ∃ k, m.b k=j
  · have hf : flag m j=true := decide_eq_true h
    obtain ⟨k,e⟩ := h
    have H := m.equal k
    rw [e] at H
    simp only [GX.PairOK,pair,hf,ite_true]
    constructor <;> omega
  · have hf : flag m j=false := decide_eq_false h
    have H := m.lower j
    simp only [GX.PairOK,pair,hf,Bool.false_eq_true,ite_false]
    constructor <;> omega

structure Resident (s : State b) (e : F → Fin q) (lab : Fin keep.card ≃ Kept keep)
    (m : Current a keep d (i+1)) : Prop where
  input : Prepared s e a d lab
  digit : (s.reg 210).val=i
  bits : 1<b
  bit : i<b
  space : Slots.base r keep.card+10*r<2^b
  weight : ∀ j : Kept keep ⊕ Fin r,
    s.mem (word b ((First.layout r keep.card).wt+number lab j)) =
      Signed.enc b (Trace.goal a d (i+1) (Wide.embed keep j))
  matched : ∀ j : Kept keep ⊕ Fin r,
    s.mem (word b ((First.layout r keep.card).flag+number lab j))=word b (flag m j).toNat
  lp : ∀ j : Kept keep ⊕ Fin r,
    s.mem (word b ((First.layout r keep.card).key+8*number lab j))=Signed.enc b (m.u j)
  rp : ∀ j : Kept keep ⊕ Fin r,
    s.mem (word b ((First.layout r keep.card).key+8*number lab j+4))=Signed.enc b (-m.v j)
  lhs : ∀ z : Fin r, Transfer.pl s r keep.card z.val=number lab (m.b z)
  rhs : ∀ z : Fin r, Transfer.pr s r keep.card z.val=number lab (m.b (m.π z))
  fitW : ∀ j, Signed.Fits b (Trace.goal a d i (Wide.embed keep j))
  fitL : ∀ j, Signed.Fits b (2*m.u j+1)
  fitR : ∀ j, Signed.Fits b (2*(-m.v j)-1)

theorem Resident.reset_input (h : Resident s e lab m) :
    Reset.Input s r keep.card i (items m lab) (Reduced.lhs m lab) (Reduced.rhs m lab) := by
  refine ⟨h.input.h₀,h.input.h₁,h.digit,h.bits,h.bit,h.space,?_,?_,?_⟩
  · intro j hj
    obtain ⟨x,rfl⟩ := number_exists (lab:=lab) hj
    rw [at_number]
    have H := h.input.datum_word (number_lt (lab:=lab) x)
    rw [item_value] at H
    exact ⟨H,h.weight x,h.matched x,h.lp x,h.rp x,valid_pair m x,h.fitW x,h.fitL x,h.fitR x⟩
  · intro z hz
    rw [Reduced.lhs,dite_eq_left hz]
    exact ⟨h.lhs ⟨z,hz⟩,number_lt _⟩
  · intro z hz
    rw [Reduced.rhs,dite_eq_left hz]
    exact ⟨h.rhs ⟨z,hz⟩,number_lt _⟩

structure Fresh (s t : State b) (e : F → Fin q) (lab : Fin keep.card ≃ Kept keep)
    (m : Current a keep d (i+1)) : Prop where
  raw : Reset.Output s t r keep.card i (items m lab) (lhs m lab) (rhs m lab)
  input : Prepared t e a d lab
  initial : GX.Prices (Wide.next m) (Wide.next m).initial
    (GX.doubled m.u m.b) (GX.doubled m.v (m.b ∘ m.π)) 0
  deficit : (Wide.next m).initial.deficit=r
  slots : ∀ j : Fin r,
    Transfer.pl t r keep.card j.val=slot lab ((Wide.next m).initial.b₀ j) ∧
    Transfer.pr t r keep.card j.val=slot lab ((Wide.next m).initial.b₁ j)
  weights : ∀ j : Kept keep ⊕ Fin r,
    (t.mem (word b ((First.layout r keep.card).obj+number lab j))).val =
      encodeInt (Prepare.padded a d (Wide.embed keep j)) ∧
    Signed.dec (t.mem (word b ((First.layout r keep.card).wt+number lab j))) = (Wide.next m).w j ∧
    t.mem (word b ((First.layout r keep.card).flag+number lab j))=word b 0
  keys : ∀ j : (Kept keep ⊕ Fin r) ⊕ Fin r,
    Adjust.At t ((First.layout r keep.card).key+8*slot lab j)
      ⟨⟨GX.doubled m.u m.b j,1,false⟩,0⟩ ∧
    Adjust.At t ((First.layout r keep.card).key+8*slot lab j+4)
      ⟨⟨-GX.doubled m.v (m.b ∘ m.π) j,0,false⟩,0⟩

theorem fresh_link (h : Resident s e lab m)
    (T : Reset.Output s t r keep.card i (items m lab) (lhs m lab) (rhs m lab)) :
    Fresh s t e lab m := by
  have hb := h.space
  have hp : Prepared t e a d lab := h.input.frame (by unfold Slots.base at hb;omega)
    (fun z hz => T.frame z (.inl (by simp only [First.layout];omega)))
  have out (j : Kept keep ⊕ Fin r) :
      Double.Output t (First.layout r keep.card) i (number lab j) (pair m j) := by
    rw [←at_number]
    exact T.items _ (number_lt j)
  refine ⟨T,hp,(Wide.next m).initial_prices,(Wide.next m).initial_deficit,?_,?_,?_⟩
  · intro z
    exact ⟨T.lhs z.val z.isLt,T.rhs z.val z.isLt⟩
  · intro j
    have ho := out j
    have hobj := hp.datum_word (number_lt (lab:=lab) j)
    rw [item_value] at hobj
    refine ⟨hobj,?_,ho.matched⟩
    rw [ho.weight,Signed.exact_decode ho.fitW,Wide.next_goal]
    rfl
  · intro j
    cases j with
    | inl z =>
      refine ⟨(out z).left,?_⟩
      have K := (out z).right
      simp only [Double.Item.right,pair,Link.neg] at K
      exact K
    | inr z =>
      have eq : (First.layout r keep.card).key+8*slot lab (.inr z)=Slots.base r keep.card+8*z.val := by
        simp only [slot,Boot.idx,Sum.map_inr,id_eq,First.layout,Slots.base]
        omega
      rw [eq]
      have L := T.left z.val z.isLt
      have R := T.right z.val z.isLt
      rw [lhs,dite_eq_left z.isLt,at_number] at L
      rw [rhs,dite_eq_left z.isLt,at_number] at R
      simp only [Double.Item.right,pair,Link.neg] at R
      exact ⟨L,R⟩

theorem execute_digit (h : Resident s e lab m) :
    ∃ t, Exec Reset.code s (Reset.clocks r keep.card-1) t ∧ Fresh s t e lab m ∧
      (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨t,E,D⟩ := Reset.execution h.reset_input
  exact ⟨t,E,fresh_link h D,Rows.saved E 190 (by decide),Rows.saved E 191 (by decide),
    Rows.saved E 192 (by decide)⟩

end
end WMI.Cost.WideOuter.Reduced


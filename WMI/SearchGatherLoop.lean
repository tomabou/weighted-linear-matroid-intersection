import WMI.SearchGatherRows

/-! # Producing the complete signed-comparison operand stream -/
namespace WMI.Search.Gather
open WMI.RAM WMI.Search.Trials
variable {b a n k i j w p c d l z r u : ℕ} {s t v : State b} {side : Bool}
variable {ids : ℕ → ℕ}
open WMI.PivotCache.IndexCopy

structure Args (s : State b) (a p n c k w d : ℕ) : Prop where
  base : s.reg 70=word b a
  line : s.reg 71=word b p
  count : s.reg 72=word b n
  tgt : s.reg 73=word b c
  rem : s.reg 74=word b k
  width : s.reg 75=word b w
  out : s.reg 76=word b d
  unit : s.reg 77=word b 1

structure Room (b a p n c k w d : ℕ) (ids : ℕ → ℕ) : Prop where
  fit : d+k*(n*(1+2*w))<2^b
  width : w<2^b
  size : n<2^b
  limit : k<2^b
  line : p+n≤d
  sources : ∀ i<n, a+ids i*w+w≤d
  targets : c+k*(1+w)≤d

theorem stripe_exec (side : Bool) (h : Args s a p n c (k+1) w d)
    (I : Index s p n ids) (R : Room b a p n c (k+1) w d ids) :
    ∃ t, Exec (stripe side) s (n*(11*w+12)+7) t ∧
      Args t a p n (c+(1+w)) k w (d+n*(1+2*w)) ∧
      Parser.Frame s t d (n*(1+2*w)) ∧
      ∀ i<n, Cell side s t (a+ids i*w) (c+1) w (d+i*(1+2*w)) (s.mem (word b c)) := by
  let v := execute stripeStart s
  have prep : RowPins v a p n (c+1) w d (s.mem (word b c)) := by
    refine ⟨h.base,h.line,h.count,?_,h.width,h.out,h.unit,?_⟩
    · change Bin.eval .add (s.reg 73) (s.reg 77)=_
      rw [h.tgt,h.unit,Parser.add]
    · change s.mem (s.reg 73)=_
      rw [h.tgt]
  have fit := R.fit
  have tgt := R.targets
  rw [Nat.succ_mul] at fit tgt
  obtain ⟨u,go,last,fr,data⟩ := rows_exec side prep (ids:=ids) I
    (by omega) R.width R.size R.line R.sources (by omega)
  have keep := rows_saved go
  have addr : u.reg 73=word b (c+1) := (keep _ (by decide)).trans prep.tgt
  have width : u.reg 75=word b w := (keep _ (by decide)).trans prep.width
  have rem : u.reg 74=word b (k+1) := (keep _ (by decide)).trans h.rem
  have unit : u.reg 77=word b 1 := (keep _ (by decide)).trans prep.unit
  rw [show n*(11*w+12)+7=stripeStart.length+(n*(11*w+12)+1+stripeEnd.length) by
      rw [show stripeStart.length=4 by rfl,show stripeEnd.length=2 by rfl];omega]
  refine ⟨_,.seq (block_exec _ s) (.seq go (block_exec _ u)),
    ⟨(keep _ (by decide)).trans h.base,(keep _ (by decide)).trans h.line,
     (keep _ (by decide)).trans h.count,?_,?_,width,last,unit⟩,fr,fun i hi => (data i hi).move (fun _ _ => rfl) (fun _ _ => rfl)
     (fun _ _ _ => rfl)⟩
  · change Bin.eval .add (u.reg 73) (u.reg 75)=_
    rw [addr,width,Parser.add,Nat.add_assoc]
  · change Bin.eval .sub (u.reg 74) (u.reg 77)=_
    rw [rem,unit,Parser.sub (by omega) R.limit,Nat.add_sub_cancel]

def Image (side : Bool) (s t : State b) (a n c k w d : ℕ) (ids : ℕ → ℕ) :=
  ∀ j<k, ∀ i<n, Cell side s t (a+ids i*w) (c+j*(1+w)+1) w
    (d+(j*n+i)*(1+2*w)) (s.mem (word b (c+j*(1+w))))

theorem run (side : Bool) (h : Args s a p n c k w d)
    (I : Index s p n ids) (R : Room b a p n c k w d ids) :
    ∃ t, Exec (code side) s (k*(n*(11*w+12)+9)+1) t ∧
      Parser.Frame s t d (k*(n*(1+2*w))) ∧ Image side s t a n c k w d ids := by
  induction k generalizing c d s with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    exact ⟨s,.stop h.rem,fun _ _ => rfl,by simp [Image]⟩
  | succ k ih =>
    obtain ⟨v,go,post,fr,data⟩ := stripe_exec side h I R
    have fit := R.fit
    have tgt := R.targets
    have limit := R.limit
    have line := R.line
    rw [Nat.succ_mul] at fit tgt
    have inp : Index v p n ids := fun i hi =>
      (fr _ (.inl (by rw [word_exact (by omega)];omega))).trans (I i hi)
    obtain ⟨t,rest,frame,tail⟩ := ih post inp
      ⟨by omega,R.width,R.size,by omega,by omega,
       fun i hi => (R.sources i hi).trans (by omega),by omega⟩
    have nz : s.reg 74≠word b 0 := by rw [h.rem];exact Emit.nz (by omega) limit
    rw [show (k+1)*(n*(11*w+12)+9)+1=1+(n*(11*w+12)+7)+1+(k*(n*(11*w+12)+9)+1) by
        rw [Nat.succ_mul k];omega,Nat.succ_mul k (n*(1+2*w))]
    refine ⟨t,.more nz go rest,fun z hz => (frame z (by omega)).trans (fr z (by omega)),?_⟩
    intro j hj i hi
    cases j with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero]
      have low := Nat.mul_le_mul_right (1+2*w) hi
      rw [Nat.succ_mul] at low
      exact (data i hi).move (fun _ _ => rfl) (fun _ _ => rfl)
        (fun z _ _ => frame _ (.inl (by rw [word_exact (by omega)];omega)))
    | succ j =>
      have δ : c+(j+1)*(1+w)=c+(1+w)+j*(1+w) := by rw [Nat.succ_mul];omega
      have bound := Nat.mul_le_mul_right (1+w) hj
      rw [Nat.succ_mul (j+1),Nat.succ_mul k] at bound
      have low := R.sources i hi
      have eq := tail j (by omega) i hi
      rw [fr _ (.inl (by rw [word_exact (by omega)];omega))] at eq
      rw [δ,show d+((j+1)*n+i)*(1+2*w)=d+n*(1+2*w)+(j*n+i)*(1+2*w) by ring]
      exact eq.move
        (fun z hz => (fr _ (.inl (by rw [word_exact (by omega)];omega))).symm)
        (fun z hz => (fr _ (.inl (by rw [word_exact (by omega)];omega))).symm)
        (fun _ _ _ => rfl)

theorem saved (go : Exec (code side) s k t) (r : Reg)
    (hr : r.val<73 ∨ r.val=75 ∨ r.val=77 ∨ 85 < r.val) : t.reg r=s.reg r := by
  apply PivotCache.Move.Preserves.value go
  cases side <;> simp only [code,stripe,stripeStart,stripeEnd,rows,row,rowStart,prices,pair,
    block,copy,store,seqRegs,Bool.false_eq_true,ite_false,ite_true,PivotCache.Move.Preserves]
  all_goals repeat' first | constructor | rintro rfl;revert hr;decide

end WMI.Search.Gather

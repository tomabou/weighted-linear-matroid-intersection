import WMI.CostReducedStart

/-! Closing the compact digit moves the actual slot flags/bases and
restores the public output ABI only on the final digit. The next warm
stage sees the completed dictionary, the original profile and the exact
signed prices; no basis is recovered by an uncharged semantic decoder. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase.Export
noncomputable section
variable {F : Type} [Field F] {q b r n d i g h P : ℕ} {a : Problem F r n}
variable {s t : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d i}
variable {B : Twin.Engines e η g h} {U : Twin.Book F r keep.card}
variable {perm : Bool→Fin (Seed.cols r keep.card) ≃ Fin (Seed.cols r keep.card)} {hb : 1≤b}

def finishScale := Cmd.seq Rebase.Export.program atEnd

structure Scalar (s : State b) (m : Current a keep d i) (lab : Fin keep.card ≃ Kept keep) : Prop where
  weight : ∀ j : Kept keep ⊕ Fin r, s.mem (word b ((First.layout r keep.card).wt+number lab j)) =
    Signed.enc b (Trace.goal a d i (Wide.embed keep j))
  left : ∀ j : Kept keep ⊕ Fin r, s.mem (word b ((First.layout r keep.card).key+8*number lab j)) =
    Signed.enc b (m.u j)
  right : ∀ j : Kept keep ⊕ Fin r, s.mem (word b ((First.layout r keep.card).key+8*number lab j+4)) =
    Signed.enc b (-m.v j)

theorem Scalar.frame (X : Scalar s m lab) (fit : Slots.base r keep.card+10*r<2^b)
    (mem : ∀ a : Word b, protectedWord r keep.card a.val → t.mem a=s.mem a) :
    Scalar t m lab := by
  have carry (p : ℕ) (wp : p<2^b) (loc : protectedWord r keep.card p) :
      t.mem (word b p)=s.mem (word b p) := mem _ (by rw [word_exact wp];exact loc)
  refine ⟨?_,?_,?_⟩
  · intro j
    have l := number_lt (lab:=lab) j
    rw [carry _ (by simp only [First.layout,Slots.base] at fit ⊢;omega)
      (by simp only [protectedWord,First.layout,Slots.base];omega)]
    exact X.weight j
  · intro j
    have l := number_lt (lab:=lab) j
    rw [carry _ (by simp only [First.layout,Slots.base] at fit ⊢;omega)
      (by simp only [protectedWord,First.layout,Slots.base];omega)]
    exact X.left j
  · intro j
    have l := number_lt (lab:=lab) j
    rw [carry _ (by simp only [First.layout,Slots.base] at fit ⊢;omega)
      (by simp only [protectedWord,First.layout,Slots.base];omega)]
    exact X.right j

theorem reportReady (H : Present B (Cold.Enter.layout B r keep.card 0 perm) U s 0 hb)
    (A : MatchMaps U m lab) (V : Profile s P lab) (K : Prepared s e a d lab) (C : Scalar s m lab)
    (space : Slots.base r keep.card+10*r≤P) (fit : SlotsInit.stop r keep.card<2^b) :
    ∃ t, Exec Rebase.Export.program s (Rebase.Export.ticks r keep.card) t ∧
      Present B (Cold.Enter.layout B r keep.card 0 perm) U t 0 hb ∧
      Reported t m lab ∧ Profile t P lab ∧ Prepared t e a d lab ∧ Scalar t m lab ∧
      t.reg 190=s.reg 190 := by
  obtain ⟨t,E,R,fr,pins⟩ := compact_report H.rows H.cols (fun side=>(H.one side).labels) A fit
  let N := H.room
  have hs : Slots.base r keep.card+10*r<2^b := by unfold SlotsInit.stop Seed.limit Seed.second Seed.first at fit;omega
  have lo : Slots.base r keep.card+10*r≤SlotsInit.stop r keep.card := by
    unfold SlotsInit.stop Seed.limit Seed.second Seed.first;omega
  have pub : Profile t P lab := V.preserve space pins.2.1 (fun z h=>fr _ (.inr (.inr h)))
  have aa : scratch r keep.card+keep.card+r<2^b := by unfold Slots.base at hs;omega
  have prep : Prepared t e a d lab := K.frame aa (fun z h=>fr _ (.inl (by
    simp only [First.layout]
    omega)))
  have keys (x : Bool) : SlotsInit.stop r keep.card ≤ (Cold.Enter.layout B r keep.card 0 perm).keys+
      (if x then 2 else 0) := N.keylow.trans (Nat.le_add_right _ _)
  have Ufit : (Cold.Enter.layout B r keep.card 0 perm).keys+4≤2^b :=
    N.keyhigh.trans ((N.bankOrder false).trans ((N.bankStop false).trans N.fit))
  refine ⟨t,E,⟨N,prep.h₀,prep.h₁,?_,?_⟩,R,pub,prep,C.frame hs fr,pins.1⟩
  · intro x
    have W := keys x
    refine ⟨?_,?_⟩
    all_goals
      rw [fr _ (.inr (.inr (by rw [word_exact (by cases x <;> simp at * <;> omega)];omega)))]
      first | exact (H.keys x).1 | exact (H.keys x).2
  · intro x
    apply N.one_mem (H.one x)
    intro z hz
    apply fr z (.inr (.inr ?_))
    rcases hz with ⟨l,u⟩|⟨l,u⟩|⟨l,u⟩|⟨l,u⟩
    · have hh := (SlotsInit.bounds x r keep.card).1
      unfold Seed.limit Seed.second Seed.first at hh
      omega
    · exact lo.trans ((N.old.low x).trans l)
    · exact lo.trans ((N.old.low false).trans ((N.prior x).trans l))
    · exact lo.trans l

theorem finish_terminal {m : Current a keep d 0}
    (H : Present B (Cold.Enter.layout B r keep.card 0 perm) U s 0 hb)
    (A : MatchMaps U m lab) (V : Profile s P lab) (K : Prepared s e a d lab) (C : Scalar s m lab)
    (space : Slots.base r keep.card+10*r≤P) (low : lowProfile r+1+keep.card≤P)
    (fit : SlotsInit.stop r keep.card<2^b) (counter : s.reg 190=word b 0) :
    ∃ t, Exec finishScale s (Rebase.Export.ticks r keep.card+(marshalTicks keep.card+1)) t ∧
      t.reg 190=word b 0 ∧
      LiftOutput.Input t (lowProfile r) (lowBasis r keep.card) (WideImage.label lab) (WideImage.basis lab m.b) ∧
      LiftOutput.Room b r keep.card (lowProfile r) (lowBasis r keep.card) := by
  obtain ⟨u,E,U,R,V,K,C,cnt⟩ := reportReady H A V K C space fit
  have h : Slots.base r keep.card+10*r<2^b := by unfold SlotsInit.stop Seed.limit Seed.second Seed.first at fit;omega
  obtain ⟨t,J,zero,Q,X⟩ := stop_now V R H.room.old.pos low h K.h₀ K.h₁ (cnt.trans counter)
  exact ⟨t,.seq E J,zero,Q,X⟩

theorem finish_live (H : Present B (Cold.Enter.layout B r keep.card 0 perm) U s 0 hb)
    (A : MatchMaps U m lab) (V : Profile s P lab) (K : Prepared s e a d lab) (C : Scalar s m lab)
    (space : Slots.base r keep.card+10*r≤P) (fit : SlotsInit.stop r keep.card<2^b)
    (counter : s.reg 190≠word b 0) :
    ∃ t, Exec finishScale s (Rebase.Export.ticks r keep.card+2) t ∧
      Present B (Cold.Enter.layout B r keep.card 0 perm) U t 0 hb ∧
      Reported t m lab ∧ Profile t P lab ∧ Prepared t e a d lab ∧ Scalar t m lab ∧
      t.reg 190=s.reg 190 := by
  obtain ⟨t,E,T,Q,V,K,C,cnt⟩ := reportReady H A V K C space fit
  exact ⟨t,.seq E (stay_live (by rw [cnt];exact counter)),T,Q,V,K,C,cnt⟩

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

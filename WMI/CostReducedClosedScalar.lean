import WMI.CostReducedFinish

/-! Closed signed endpoint image from the actual sequence of key edits.
The next digit consumes the actual signed values and counted basis flags. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h P : ℕ} {a : Problem F r n}
variable {s : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {m : Current a keep d (i+1)}
variable {out : WMI.Cost.Wide.Semantic.Phase m}
variable {f : WMI.GX.Net.V (Kept keep ⊕ Fin r) r → Bool}

theorem close_scalar (full : out.state.deficit=0) (A : Edit.Aligned out.p out.q.labels)
    (tags : ∀ j, out.p.tag (.inl j)=number lab j)
    (I : Edit.Initial out s (First.layout r keep.card).key f)
    (w : ∀ j : Kept keep ⊕ Fin r, s.mem (word b ((First.layout r keep.card).wt+number lab j)) =
      Signed.enc b ((Wide.next m).w j)) : Scalar s (close m out full) lab := by
  obtain ⟨_,_,_,_,L,R⟩ := close_data full
  refine ⟨?_,?_,?_⟩
  · intro j
    change _ = Signed.enc b ((Trace.goal a d i ∘ Wide.embed keep) j)
    rw [←Wide.next_goal m]
    exact w j
  · intro j
    have X := A.exists_at out.q.hl (false,.inl j)
    have K := I _ _ (by rw [List.getElem?_map,X];rfl)
    have spec := K.1
    change Signed.dec (s.mem (word b ((First.layout r keep.card).key+
      4*Edit.recordId false (out.p.tag (.inl j)))))=out.x (.inl j) at spec
    rw [tags,show 4*Edit.recordId false (number lab j)=8*number lab j by
      simp [Edit.recordId];omega] at spec
    rw [L]
    change s.mem _=Signed.enc b (out.x (.inl j))
    rw [←spec,Edit.enc_dec]
  · intro j
    have X := A.exists_at out.q.hl (true,.inl j)
    have K := I _ _ (by rw [List.getElem?_map,X];rfl)
    have spec := K.1
    change Signed.dec (s.mem (word b ((First.layout r keep.card).key+
      4*Edit.recordId true (out.p.tag (.inl j)))))= -out.y (.inl j) at spec
    rw [tags,show 4*Edit.recordId true (number lab j)=8*number lab j+4 by
      simp [Edit.recordId];omega,←Nat.add_assoc] at spec
    rw [R]
    change s.mem _=Signed.enc b (-out.y (.inl j))
    rw [←spec,Edit.enc_dec]

theorem ready_after_tick (A : Prepared s e a d lab) (W : Scalar s m lab) (R : Reported s m lab)
    (S : DigitFits m b) (space : Slots.base r keep.card+10*r<2^b)
    (counter : (s.reg 190).val=i+1) :
    Resident (execute Counter.tick s) e lab m := by
  have tick := Counter.step (s:=s) (i:=i) counter
  refine ⟨⟨A.h₀,A.h₁,A.objective,A.dummy,A.left,A.right⟩,tick.2.1,S.bits,S.bit,space,W.weight,?_,
    W.left,W.right,R.left,R.right,S.weight,S.left,S.right⟩
  intro j
  exact R.flag j

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

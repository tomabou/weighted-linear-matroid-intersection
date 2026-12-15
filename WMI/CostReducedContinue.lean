import WMI.CostReducedResumeGeneric
import WMI.CostReducedRegisterGeneric
import WMI.PivotRegisterHit

/-! After an actual accepted compact or full search suffix, commit the
same two key tapes and decrement the hardware deficit. No standalone
Problem admissibility enters this stage-level command. -/
namespace WMI.PivotCache.Rebase.Register.Generic
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase.Register
noncomputable section
variable {E F : Type} [Field F] [DecidableEq F] [DecidableEq E] {b r n q g h cap M M' y j : ℕ}
  {s t : State b} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z : Stage c E E} {es : List Event} {f : V E r→Bool}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd}

theorem continued (sp : Twin.Space q r n g h) (align : Edit.Aligned u.p u.q.labels)
    (labels : u.q.labels.length=n+r) (small : u.Small M) (fitSmall : 2*(M+1)<2^b)
    (newSmall : z.Small M') (newFit : 2*(M'+1)<2^b) (safe : 2*(u.q.top+es.length+1)+1<2^b)
    (rows : t.mem (word b 0)=word b r) (cols : t.mem (word b 1)=word b n)
    (deficit : t.mem (word b (P.cell n+4))=word b u.state.deficit)
    (hit : u.Commit z cap es) (D : Delivery (n:=n) P probe s u)
    (K : Ticket D t) (lower : Lower s t r n) (I : Edit.Initial u s (keybase r n) f) :
    let live := answer (u.liveEntry D.lo).tape
    ∃ v k, Exec (winning P.reserve y j) t k v ∧
      k≤P.reserve+67+53*live.length+cost P.reserve y j .win ∧
      StateOut v r n z.state.deficit (t.reg 141).val z.q.top (P.cell n) (ptr y n) (ptr j n) ∧
      Edit.Initial z v (keybase r n) (Edit.flag u f live) ∧
      (v.reg 141).val=(t.reg 141).val ∧
      (∀ x : Word b, x.val≠P.cell n+4 →
        (x.val<keybase r n ∨ keybase r n+8*(n+r+r)≤x.val) →
        (x.val<D.tape+2*live.length ∨ D.tape+3*live.length≤x.val) → v.mem x=t.mem x) := by
  intro live
  obtain ⟨k,o,go,pay,keys,clock,cursor,_,_,_,_,clean⟩ :=
    Resume.Generic.patch sp align labels small fitSmall newSmall newFit safe rows cols hit D K lower I
  have gap := Kept.low K
  have high := Kept.high K
  have ss : Seed.limit r n ≤ P.cell n := ((Nat.le_add_right _ _).trans (P.arrays sp)).trans (P.region 0 sp).1
  have base : keybase r n+8*(n+r+r)≤Seed.limit r n := by
    unfold keybase First.layout Seed.limit Seed.second Seed.first Slots.base;dsimp;omega
  have begin : 1<keybase r n := by have := sp.pos;unfold keybase First.layout;dsimp;omega
  have fit : P.cell n+4<2^b := by omega
  have b₀ : o.mem (word b 0)=word b r := (clean _ (.inl (by rw [word_exact (by omega)];omega))
    (.inl (by rw [word_exact (by omega)];omega))).trans rows
  have b₁ : o.mem (word b 1)=word b n := (clean _ (.inl (by rw [word_exact (by omega)];omega))
    (.inl (by rw [word_exact (by omega)];omega))).trans cols
  have D' : o.mem (word b (P.cell n+4))=word b (z.state.deficit+1) := by
    rw [clean _ (.inr (by rw [word_exact fit];omega)) (by rw [word_exact fit];omega),
      hit.same_delta.1]
    exact deficit
  have L : u.state.deficit≤r := (u.seed_bounds 0).2
  have bits : r<2^b := by unfold Seed.limit Seed.second Seed.first at ss;omega
  have init : StateIn o r n z.state.deficit (t.reg 141).val z.q.top (P.cell n) .win :=
    ⟨b₀,b₁,D',by rw [hit.same_delta.1];omega,cursor.trans (word_round _).symm,clock⟩
  obtain ⟨v,E,Q,F⟩ := Register.exec (j:=P.reserve) init y j
  change StateOut v r n z.state.deficit (t.reg 141).val z.q.top (P.cell n) (ptr y n) (ptr j n) at Q
  change (∀ x : Word b, x≠word b (P.cell n+4) → v.mem x=o.mem x) at F
  have wr (x : Word b) (h : x.val≠P.cell n+4) : v.mem x=o.mem x :=
    F _ (by intro e;exact h ((congrArg Fin.val e).trans (word_exact fit)))
  have same : z.q.labels=u.q.labels := by
    obtain ⟨_,_,ps,_,m,_,_,_,_,_,hl,_,_,_,_,_,_,_,_,_,_,_⟩ := hit
    exact hl
  dsimp only [live]
  refine ⟨v,_,.seq go E,by omega,Q,?_,?_,?_⟩
  · apply Emit.Old.keep keys
    · rw [List.length_map,Physical.Book.Link.size,same,labels];omega
    · intro x _ h
      rw [List.length_map,Physical.Book.Link.size,same,labels] at h
      exact wr _ (by omega)
  · rw [Q.args.low,word_exact (t.reg 141).isLt]
  · intro x h p j
    exact (wr x h).trans (clean x p j)

end
end WMI.PivotCache.Rebase.Register.Generic

import WMI.PivotRegisterFrame
import WMI.PivotTwinDualPeriod
import WMI.PivotPatchSuccess

/-!
# Sparse hit transition

The read cursor and the two clocks passed to the next trial come from
the physical parser and the edited price tape. The primal and dual
banks are not rearranged or recopied. Only live targets are masked.
-/
namespace WMI.PivotCache.Rebase.Register
open WMI.RAM WMI.Search WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Contract WMI.Cost WMI.Cost.Trace WMI.Packed.Walk WMI.PivotCache.Bank
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.Twin.Journal WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
variable {F : Type} [Field F] {b r n i d a p cap lo q g h j k y Q H kd : ℕ}
  {s t v : State b} {A : Problem F r n} {m : Match A d (i+1)}
  {u z : Solver.Phase m} {es : List Event}
  {e : F ≃ Fin q} {η : ℝ} {P : Engines e η g h} {probe : Cmd} {B T : Twin.Book F r n}
  {f : V (Solver.Ground n r) r → Bool} {Z : TwinDual.Layout r n} {hb : 2^H≤b}

variable [DecidableEq F]

def winning (j y Q : ℕ) :=
  Cmd.seq (Resume.success j) (Register.code j y Q .win)

theorem continued (ha : A.admissible d) (width : Range r n d b) (active : Active m)
    (W : Ready P Z H hb y j u B s)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H) (hit : u.Commit z cap es)
    (I : Present P Z T t H hb) (sl : T.slack) (O : Official T z)
    (K : Ticket D t) (U : Mark.Image t (P.cell n+5) z)
    (within : (t.reg 141).val ≤ r) (cur : z.q.Cursor (t.reg 141).val)
    (fr : TwinDual.Retained D Z H t) :
    let live := answer (u.liveEntry D.lo).tape
    ∃ v k, Exec (winning P.reserve y j) t k v ∧
      k ≤ P.reserve+67+53*live.length + cost P.reserve y j .win ∧
      Ready P Z H hb y j z T v ∧ (v.reg 141).val=(t.reg 141).val ∧
      (∀ x : Word b, x.val<keybase r n ∨ (keybase r n+8*(n+r+r)≤x.val ∧ x.val≤P.cell n) →
          v.mem x=t.mem x) := by
  intro live
  obtain ⟨f,keys⟩ := W.initial
  obtain ⟨lo,U₀⟩ := W.port
  have stamp := W.phase.hit ha.1 hit
  have A' := official ha W.aligned W.phase
  obtain ⟨ops,o,go,pay,tape,clock,cursor,_,_,_,_,clean,_⟩ :=
    Resume.patch ha width active A' W.phase I.rows I.cols hit D K fr.1 keys
  have high : P.cell n+5+(n+r+r)≤D.first := S.marks
  have span := D.bounds
  have low := S.below
  have start := D.start
  have end₀ : P.cell n+4<2^b := by omega
  have end₁ : P.cell n<2^b := by omega
  have lim := tape_low r n
  have bot : Seed.limit r n ≤ stop Z q H := (Nat.le_add_right _ _).trans I.room.slots_low
  have beg : 1<keybase r n := by have := ha.1;unfold keybase First.layout;dsimp;omega
  have J := keep_price (t:=o) I (fun x hl hu => clean _ (by omega) (.inl (by omega)))
  have oldCount : o.mem (word b (P.cell n+4))=word b u.state.deficit := by
    have hw := word_exact (b:=b) end₀
    rw [clean _ (.inr (by omega)) (.inl (by omega)),
      fr.2 _ (by omega) (by omega) (.inr hw.ge) (.inl (by unfold maskStart;omega))]
    exact U₀.pins.image
  have oldDigit : Twin.Spill.Parked o P.reserve n (word b i) := by
    have hw := word_exact (b:=b) end₁
    change o.mem (word b (P.cell n))=_
    rw [clean _ (.inr (by omega)) (.inl (by omega)),
      fr.2 _ (by omega) (by omega) (.inl hw.le) (.inl (by unfold maskStart;omega))]
    exact W.digit
  have cut : z.q.cut=0 := by
    obtain ⟨_,_,ps,_,m,_,_,_,_,_,_,_,_,hc,_⟩ := hit
    exact hc.trans U₀.cut
  have dec := hit.same_delta.1
  have cap := W.phase.clock.2.1
  have init : StateIn o r n z.state.deficit (t.reg 141).val z.q.top (P.cell n) .win :=
    ⟨J.rows,J.cols,by rw [dec];exact oldCount,by omega,
      cursor.trans (word_round _).symm,clock⟩
  obtain ⟨v,reg,pins,mem⟩ := Register.exec (j:=P.reserve) init y j
  have eq (x : Word b) (h : x.val≠P.cell n+4) : v.mem x=o.mem x := by
    apply mem x
    intro e
    exact h ((congrArg Fin.val e).trans (word_exact end₀))
  have marks := U.frame (t:=v) (by omega)
    (fun x hl hu => (eq x (by omega)).trans (clean _ (.inr (by omega)) (.inl (by omega))))
  refine ⟨v,_,.seq go reg,Nat.add_le_add_right pay _,
    recovered ha W.position J sl O stamp tape oldDigit pins marks cut cur within
      (fun x h => eq _ (by omega)),?_,?_⟩
  · rw [pins.args.low]
    exact word_exact (t.reg 141).isLt
  · intro x hx
    exact (eq x (by omega)).trans (clean _ (by omega) (.inl (by omega)))

end WMI.PivotCache.Rebase.Register

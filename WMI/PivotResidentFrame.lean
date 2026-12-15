import WMI.PivotRegisterOuter
import WMI.PivotTwinVMetered
import WMI.PivotScaleLedger

/-!
# Success and exhaustion with a resident transposed V factor

The period writes the transpose slabs on a successful exchange. Therefore
the invariant for the read-only directory starts at VBank.top, rather
than at the earlier end of the numerical cells. Only the low tape and
the journal above these slabs must be carried across a period.
-/
namespace WMI.PivotCache.TwinDual.VBank
open WMI.PivotCache.TwinDual
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
open WMI.PivotCache.Seed WMI.PivotCache.Twin.Journal WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Engines side Book Pins)
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] {b q r n H g h d i cap : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {hb : 2^H≤b}
  {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)}
  {raw : Problem F r n} {M : Cost.Trace.Match raw d (i+1)} {u u' : Solver.Phase M}
  {es : List Event} {probe : Cmd}

theorem factor_frame (I : Live P B s H hb perm) (sl : B.slack)
    (L : 2^H≤n+2) (fit : P.cell n≤2^b)
    (A : Present P (Z P r n H perm) B t H hb)
    (fr : ∀ a : Word b, stop (Z P r n H perm) q H≤a.val → a.val<P.cell n → t.mem a=s.mem a) :
    Live P B t H hb perm := by
  let R := I.axes.room
  refine ⟨A,?_⟩
  intro x j i a
  let ds := ReverseV.stride r q H
  have hj : j.val < (B.cache x).history.length := by simpa only [CrossBlock.permute_length] using j.isLt
  have count := sl x
  unfold blockSize at count
  have rN := Nat.sqrt_le_self r
  have k : j.val≤r := by omega
  have kFit : (j.val/(2^H))*q+q≤ds := ReverseV.slot_bound k
  have hb := (e a).isLt
  have h := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have hc : addr P n x+(cols r n)*ds≤P.cell n := by
    have q := PlaceFixed.vTranspose_fits (H:=H) R.old
    have k := PlaceFixed.slab_limit P R.old
    change cols r n*ds≤PlaceFixed.slabWidth _ _ at q
    unfold addr PlaceFixed.slabBase at k ⊢
    cases x <;> simp [slot] at * <;> omega
  have lo := after R L x
  have hf : addr P n x+i.val*ds+(j.val/(2^H))*q+(e a).val<P.cell n := by omega
  have bound := word_exact (b:=b) (hf.trans_le fit)
  rw [hit,RowMajor.slot_word]
  change _ ↔ _
  rw [fr _ (by rw [bound];omega) (by rw [bound];exact hf)]
  simpa only [hit,RowMajor.slot_word] using I.factor x j i a

end WMI.PivotCache.TwinDual.VBank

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

open WMI.PivotCache.Twin.OuterPins WMI.Search.Cut Finset
variable [DecidableEq F] {orig : State b} {C : Calls} {K R : ℝ} {G : Directory P m b H}
  {perm : Shift r n} {xs : List (Solver.Phase m × ℕ × List Event)} {τ : List Cost.Entry}


namespace Resident
set_option maxHeartbeats 1600000
theorem continued (ha : A.admissible d) (width : Range r n d b) (active : Active m)
    (W : Ready P Z H hb y j u B s)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H) (hit : u.Commit z cap es)
    (I : Present P Z T t H hb) (sl : T.slack) (O : Official T z)
    (K : Ticket D t) (U : Mark.Image t (P.cell n+5) z)
    (within : (t.reg 141).val ≤ r) (cur : z.q.Cursor (t.reg 141).val)
    (fr : VBank.RetainedAbove D t) (hi : VBank.top P n+2≤P.cell n) :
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


end Resident
end WMI.PivotCache.Rebase.Register

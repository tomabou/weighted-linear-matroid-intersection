import WMI.PivotReverseMirrorPeriod
import WMI.PivotResidentFrame
import WMI.GXActiveOrder

/-! # Carry both active order witnesses through a physical edit -/
namespace WMI.PivotCache.ReverseMirror.Place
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
  {perm : Bool → Fin (cols r n) ≃ Fin (cols r n)} {ρ : Equiv.Perm (Fin r)}
  {raw : Problem F r n} {M : Cost.Trace.Match raw d (i+1)} {u u' : Solver.Phase M}
  {es : List Event} {probe : Cmd}

variable [DecidableEq F]

omit [DecidableEq F] in
private theorem preserve_mirror {D : Cache F r (cols r n)}
    (A : Image e ρ D s (Place.u P n) (baseline P n) H hb)
    (R : Room P (VBank.Z P r n H perm) H b) (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (cap : D.history.length≤r+1) (fr : ∀ z : Word b, start P n≤z.val → z.val<P.cell n → t.mem z=s.mem z) :
    Image e ρ D t (Place.u P n) (baseline P n) H hb := by
  have Z := ordered R hL
  have k := limit_cell P R.old
  have Bfit : baseline P n+cols r n*Rows.stride r q (2^H)≤2^b :=
    (Z.2.2.2.1.trans ((Nat.le_add_right _ _).trans (Z.2.2.2.2.trans ((Nat.le_add_right _ _).trans (k.trans fit)))))
  refine ⟨?_,CrossBlock.BaseTranspose.keep A.base Bfit ?_⟩
  · intro i j l hl
    apply PlaneTerm.enc_keep e _ _ (A.u i j l hl)
    · have Ji : j.val≤r := by have := j.isLt;omega
      have J := Nat.mul_le_mul_right q (Nat.succ_le_succ Ji)
      rw [Nat.succ_mul] at J
      change j.val*q+q≤Start.leftStride q r at J
      have X := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at X
      have X' : r*Start.leftStride q r≤(r+1)*Start.leftStride q r :=
        Nat.mul_le_mul_right _ (Nat.le_succ r)
      have t := Z.2.1.trans ((Nat.le_add_right _ _).trans (Z.2.2.1.trans ((Nat.le_add_right _ _).trans Bfit)))
      omega
    · intro a ax ah
      apply fr
      · unfold Place.u region at ax
        omega
      · have J : j.val*q+q≤Start.leftStride q r := by
          have hj : j.val≤r := by have := j.isLt;omega
          have J := Nat.mul_le_mul_right q (Nat.succ_le_succ hj)
          rw [Nat.succ_mul] at J
          exact J
        have X := Nat.mul_le_mul_right (Start.leftStride q r) (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at X
        have L := Z.2.1
        rw [Nat.succ_mul] at L
        have z₀ := Z.2.2.1
        have z₁ := Z.2.2.2.1
        have z₂ := Z.2.2.2.2
        omega
  · intro a sa ea
    apply fr
    · unfold baseline region at sa
      omega
    · exact ea.trans_le (Z.2.2.2.1.trans ((Nat.le_add_right _ _).trans
        (Z.2.2.2.2.trans ((Nat.le_add_right _ _).trans k))))


omit [DecidableEq F] in
theorem preserve_maps (I : Maps P s r n H ρ) (R : Room P (VBank.Z P r n H perm) H b)
    (hL : 2^H≤n+2) (fit : P.cell n≤2^b)
    (fr : ∀ a : Word b, stop (VBank.Z P r n H perm) q H≤a.val → a.val<P.cell n → t.mem a=s.mem a) :
    Maps P t r n H ρ := by
  have O := ordered R hL
  have N := limit_cell P R.old
  have uPre : Place.u P n≤stage P n := (Nat.le_add_right _ _).trans O.2.1
  have sPre : stage P n≤baseline P n := (Nat.le_add_right _ _).trans O.2.2.1
  have bPre : baseline P n≤tile P n := (Nat.le_add_right _ _).trans O.2.2.2.1
  have tPre : tile P n≤P.cell n :=
    (Nat.le_add_right _ _).trans (O.2.2.2.2.trans ((Nat.le_add_right _ _).trans N))
  exact map_frame I R hL fit (fun a lo hi=>fr a ((reverse_before R hL).trans lo)
    (hi.trans_le (uPre.trans (sPre.trans (bPre.trans tPre)))))


omit [DecidableEq F] in
theorem carry (I : Live P B s H hb perm ρ) (sl : B.slack)
    (L : 2^H≤n+2) (fit : P.cell n≤2^b)
    (A : Present P (VBank.Z P r n H perm) B t H hb)
    (fr : ∀ a : Word b, stop (VBank.Z P r n H perm) q H≤a.val → a.val<P.cell n → t.mem a=s.mem a) :
    Live P B t H hb perm ρ := by
  have c : (numerical B perm).history.length≤r+1 := by
    have h := sl true
    unfold blockSize at h
    have k := Nat.sqrt_le_self r
    rw [numerical,CrossBlock.permute_length]
    omega
  exact ⟨VBank.factor_frame I.primal sl L fit A fr,
    preserve_maps I.selectors A.room L fit fr,
    preserve_mirror I.mirror A.room L fit c
      (fun z a b => fr z ((reverse_before A.room L).trans a) b)⟩

end WMI.PivotCache.ReverseMirror.Place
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


namespace Axis
variable {θ : Equiv.Perm (Fin r)}
set_option maxHeartbeats 1600000

def order (u : Solver.Phase m) (perm : Shift r n) (θ : Equiv.Perm (Fin r)) :=
  u.ActiveOrder (fun x => ((perm false).symm (Seed.index r n (.inl x))).val)
    (fun j => (θ.symm j).val)

structure Aligned (P : Engines e η g h) (u : Solver.Phase m)
    (B : Twin.Book F r n) (s : State b) (hb : 2^H≤b) (perm : Shift r n) : Prop where
  body : ∃ θ, ReverseMirror.Place.Live P B s H hb perm θ ∧ order u perm θ

structure Primed (G : Directory P m b H) (orig : State b) (hb : 2^H≤b)
    (u : Solver.Phase m) (B : Twin.Book F r n) (perm : Shift r n) (s : State b) : Prop where
  base : Forward G orig hb u B perm s
  fresh : ∃ θ, ReverseMirror.Place.Maps P s r n H θ ∧ order u perm θ

theorem continued (ha : A.admissible d) (width : Range r n d b) (active : Active m)
    (W : Ready P Z H hb y j u B s)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H) (hit : u.Commit z cap es)
    (I : Present P Z T t H hb) (sl : T.slack) (O : Official T z)
    (K : Ticket D t) (U : Mark.Image t (P.cell n+5) z)
    (within : (t.reg 141).val ≤ r) (cur : z.q.Cursor (t.reg 141).val)
    (fr : ReverseMirror.Place.RetainedAbove D t) (hi : ReverseMirror.Place.top P n+2≤P.cell n) :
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


end Axis
end WMI.PivotCache.Rebase.Register

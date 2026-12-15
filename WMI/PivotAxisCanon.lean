import WMI.PivotAxisIota
import WMI.PivotAxisHigh

/-! # Restoring canonical columns at a scale boundary

The final epoch may have arbitrary stale positioning. Absolute identity
is generated from the two dimension words; the same paid stable
permutation kernel relocates every live packet before the singleton patch.
-/
namespace WMI.PivotCache.Rebase.Register.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n g h d i k y H Q : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d i}


open WMI.PivotCache.TwinDual (bankTop bankEnd)
set_option maxHeartbeats 1000000


open WMI.PivotCache.TwinDual

def back (P : Engines e η g h) (Q : ℕ) :=
  Cmd.seq (tables (SortedStep.slot P) false)
    (.seq (Height.code Q) (Recode.Place.fixedCode P))

def backFee (P : Engines e η g h) (H r n Q : ℕ) :=
  2*(SortedStep.slot P+52+6*cols r n)+Height.clocks Q n+Recode.Place.fixedFee P H r n

theorem back_exec {π : Shift r n}
    (D : Cold.Primal P (PlaceFixed.layout P r n H π) B s H hb)
    (clean : B.Empty) (hL : 2^H≤n+2)
    (hi : ptr (SortedStep.slot P+3) n < 2^b) (hb' : 1<b)
    (ph : H=depth r n Q) (pow : r^(3*(Q+4))<2^b) :
    ∃ t k, Exec (back P Q) s k t ∧ k≤backFee P H r n Q ∧ Base P B t hb ∧
      ∀ x : Word b, x.val<SlotsInit.stop r n ∨
        (P.cell n-2≤x.val ∧ x.val<ptr (SortedStep.slot P) n) → t.mem x=s.mem x := by
  let Z := PlaceFixed.layout P r n H π
  let j := SortedStep.slot P
  have M := D.room
  have lim : stop Z q H+4≤P.cell n := PlaceFixed.stops_before_spill P M.old hL π
  have low : stop Z q H≤P.cell n := by omega
  have near : P.cell n+5≤ptr j n := SortedStep.headroom P n
  have far : 4*ptr j n<2^b := SortedStep.wide P n (M.old.pos.trans_le M.old.rank) hi
  have bound : 5*cols r n≤ptr j n :=
    (Recode.Place.numerical M low hi).2.1
  have a₀ : here j r n false false = 2*ptr j n := rfl
  have a₁ : here j r n false true = 3*ptr j n := rfl
  obtain ⟨v,k,K,kb,F,fr⟩ :=
    tables_exec (j:=j) (live:=false) D.rows D.cols hb' (by omega) (by omega) (by omega)
  have L : SlotsInit.stop r n≤stop Z q H := M.slots_low
  have mv (a : Word b) (ha : a.val<ptr j n) : v.mem a=s.mem a := by
    apply fr; intro x; cases x <;> omega
  have scan : (Z.data false).scan≤stop Z q H := (M.scanOrder false).trans (M.revStop false)
  have V := D.keep (t:=v) (fun a h=>mv a (h.trans_le (scan.trans (low.trans
    ((Nat.le_add_right _ 5).trans near)))))
  have hn : n+2<2^b := by unfold Seed.cols at bound;omega
  obtain ⟨w,hw,mw,_,_,_,hd,hl⟩ := Height.exec V.rows V.cols pow hn hb'
  have W := V.keep (t:=w) (fun a _=>congrFun mw a)
  have fw (x : Bool) : Position.Forward w (SortedStep.place j n x) (ident r n x) := by
    intro l;rw [mw];exact F x l
  obtain ⟨t,l,T,lb,U,ft⟩ :=
    SortedStep.fixed W clean hL low hi (by rwa [ph]) (by rwa [ph]) fw
  refine ⟨t,_,.seq K (.seq hw T),?_,base_of_primal U clean,?_⟩
  · change k≤2*(SortedStep.slot P+52+6*cols r n) at kb
    unfold backFee
    omega
  · intro x hx
    change x.val<SlotsInit.stop r n ∨ (P.cell n-2≤x.val ∧ x.val<ptr j n) at hx
    have h : x.val<ptr j n := by omega
    have dis : x.val<SlotsInit.stop r n ∨ stop Z q H≤x.val ∧ x.val<ptr j n := by omega
    exact (ft x dis).trans ((congrFun mw x).trans (mv x h))

end WMI.PivotCache.Rebase.Register.Packet

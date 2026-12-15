import WMI.PivotAxisBoot
import WMI.PivotResidentFee
import WMI.StepBasisPhase
import WMI.GXActiveOrder

/-! # Physical rank, right basis, and packet loading after a miss. -/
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


open WMI.StepTranspose
variable {ρ : ℝ} {c : ℕ}

theorem prime (U : SortedStep.Ordered P orig H hb z B perm s)
    (ha : A.admissible d) (hi : ptr (SortedStep.slot P+3) n<2^b)
    (hL : 2^H≤n+2) :
    ∃ t k, Exec (BasisInstall.Boot.fixed P) s k t ∧ k≤BasisInstall.Boot.fixedFee P H r n ∧
      Primed (plain P m b H) orig hb z B perm t ∧
      t.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧
      ∀ x : Word b, x.val<keybase r n → t.mem x=s.mem x := by
  obtain ⟨f,K⟩ := U.initial
  obtain ⟨t,k,θ,run,paid,mp,right,HD,HL,fr⟩ :=
    BasisInstall.Boot.official_exec U.primal ha U.aligned U.stamp K U.clock hL hi U.depth U.lanes
  have M := U.primal.room
  have start := ReverseMirror.Place.reverse_before M hL
  have lo : Seed.limit r n≤ReverseMirror.Place.start P n :=
    (Nat.le_add_right _ _).trans (M.slots_low.trans start)
  have hp := ReverseMirror.Place.top_cell P M.old
  have mid : ReverseMirror.Place.start P n≤ReverseMirror.Place.top P n := by
    unfold ReverseMirror.Place.start ReverseMirror.Place.top PlaceFixed.slabBase;omega
  have room := SortedStep.wide P n (M.old.pos.trans_le M.old.rank) hi
  have high := SortedStep.headroom P n
  have fit : Seed.limit r n<2^b := by omega
  have lim := tape_low r n
  have rest := U.primal.keep (t:=t)
    (fun x hx=>fr x (.inl (hx.trans_le ((M.scanOrder false).trans ((M.revStop false).trans start)))))
  have low (x : Word b) (hx : x.val<keybase r n) := fr x (.inl (by omega))
  have top (x : Word b) (hx : ReverseMirror.Place.top P n≤x.val) := fr x (.inr hx)
  have pos : (word b (P.cell n+4)).val=P.cell n+4 := word_exact (by omega)
  refine ⟨t,k,run,paid,⟨⟨?_,U.empty,U.aligned,data_keep U.data fit low,
    ⟨f,keep_initial U.stamp K fit (fun x hx=>fr x (.inl (hx.trans_le lo)))⟩,trivial,
    U.pins.move (fun x a c=>top x (by omega)) (by omega),HL,HD⟩,θ,mp,?_⟩,
    top _ (by omega),low⟩
  · exact ⟨rest.room,rest.rows,rest.cols,fun x=>(rest.one x).packed,
      fun x=>(rest.one x).labels,fun x=>(rest.one x).pos,fun x=>(rest.one x).eval⟩
  · exact Stage.ActiveOrder.fromSorted U.aligned.tags (U.ordered false) right

def reorder (P : Engines e η g h) (Q : ℕ) :=
  Cmd.seq (SortedStep.update P Q) (BasisInstall.Boot.fixed P)

noncomputable def reorderFee (P : Engines e η g h) (c Q H r n : ℕ) (ρ : ℝ) :=
  SortedStep.updateFee P c Q H r n ρ + BasisInstall.Boot.fixedFee P H r n

theorem reorder_exec (J : Jumped P (VBank.Z P r n H perm) H hb u z es B s)
    (miss : u.Restart z cap es) (stamp : Stamp u)
    (ha : A.admissible d) (R : Range r n d b) (act : Active m)
    (hi : ptr (SortedStep.slot P+3) n<2^b) (D : Dyadic r n H ρ)
    (hC : b≤c*r) (pins : Image orig s (P.cell n))
    (ph : H=depth r n Q) (pow : r^(3*(Q+4))<2^b) :
    ∃ T ord t k, Exec (reorder P Q) s k t ∧ (k:ℝ)≤reorderFee P c Q H r n ρ ∧
      Primed (plain P m b H) orig hb z T ord t ∧
      t.mem (word b (P.cell n+4))=s.mem (word b (P.cell n+4)) ∧
      ∀ x : Word b, x.val<keybase r n → t.mem x=s.mem x := by
  obtain ⟨v,k,ord,go,paid,U,top,low⟩ := SortedStep.updated J miss stamp ha R act hi D hC pins ph pow
  obtain ⟨t,l,done,fee,V,high,old⟩ := prime U ha hi (D.lanes.trans (D.width.trans (Nat.le_add_right _ _)))
  refine ⟨B,ord,t,_,.seq go done,?_,V,high.trans top,fun x h=>(old x h).trans (low x h)⟩
  rw [Nat.cast_add]
  exact add_le_add paid (by exact_mod_cast fee)

end Axis
end WMI.PivotCache.Rebase.Register

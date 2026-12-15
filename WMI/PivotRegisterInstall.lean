import WMI.PivotRegisterEnter

/-! # Install the initial or a freshly repriced numerical Step -/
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

open WMI.PivotCache.Twin.OuterPins
variable [DecidableEq F] {orig : State b} {C : Calls} {K : ℝ} {G : Directory P m b H}
  {perm : Shift r n}

def activateFee (P : Engines e η g h) (r n H y j : ℕ) (mode : Mode) :=
  dualCost P r n H+cost P.reserve y j mode+ResetMask.length r (n+r)

theorem install (ha : A.admissible d) (active : Active m) (dim : Cap P r n H b y)
    (D : Forward G orig hb (initial m) B perm s) (counter : orig.reg 190=word b i) (j : ℕ) :
    ∃ t k, Exec (activate P y j .boot) s k t ∧
      k+1≤activateFee P r n H y j .boot ∧
      Live G orig (PlaceFixed.layout P r n H perm) hb y j (initial m) B t ∧
      ∀ x : Word b, x.val<SlotsInit.stop r n → t.mem x=s.mem x :=
  activated (mode:=.boot) ha dim D counter (Stamp.begin active ha.1) rfl rfl
    ⟨D.bare.rows,D.bare.cols,(round m).initial_deficit,rfl,rfl⟩ (by intro h;cases h) j

theorem again (ha : A.admissible d) (dim : Cap P r n H b y)
    (D : Forward G orig hb z B perm s) (counter : orig.reg 190=word b i)
    (U : Stamp u) (cut : u.q.cut=0) (step : u.Restart z cap es)
    (old : s.mem (word b (P.cell n+4))=word b u.state.deficit) (j : ℕ) :
    ∃ t k, Exec (activate P y j .miss) s k t ∧
      k+1≤activateFee P r n H y j .miss ∧
      Live G orig (PlaceFixed.layout P r n H perm) hb y j z B t ∧
      ∀ x : Word b, x.val<SlotsInit.stop r n → t.mem x=s.mem x := by
  have clock := U.dark step
  obtain ⟨_,_,_,_,_,_,_,same,_,_,_,_,_,_,hl,_,_,next,top,_,_,mask⟩ := step
  refine activated (mode:=.miss) ha dim D counter clock (by rw [hl,mask]) (next.trans cut)
    ⟨D.bare.rows,D.bare.cols,?_,rfl,?_⟩ (by intro h;cases h) j
  · rw [same];exact old
  · rw [top,U.labels,Solver.length]

end WMI.PivotCache.Rebase.Register

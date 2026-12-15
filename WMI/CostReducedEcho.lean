import WMI.CostReducedNativeHooks
import WMI.GXEchoMiss
import WMI.GXCompactHigh
import WMI.CostReducedCutCarry

/-! Actual compact mirror lifecycle. The local search and mirror-building
suppliers are isolated, while the fixed boot/rank/populate/queue/replay
commands and their geometric charges are already connected. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link WMI.Search
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.PivotCache.Twin.OuterPins WMI.PivotCache.ScaleLoop WMI.StepTranspose
open WMI.PivotCache.Bank
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h cut y j : ℕ} {a : Problem F r n}
variable {o : State b} {e : F ≃ Fin q} {η K A : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)} {hb : 1<b}
variable {setup left right populate : Cmd}
local instance decEqEcho : DecidableEq F := Classical.decEq F

def compactEcho (B : Twin.Engines e η g h) (y j : ℕ) (setup left right populate : Cmd) :=
  compactCycle B y j (Register.Generic.initialPrep B populate y j)
    (Register.Generic.Echo.lap B (Register.Generic.highProbe setup left right)
      (.seq (Register.Generic.rearrange B) populate) y j)

theorem echo_hooks
    (ha : a.admissible d) (budget : Budget m) (bounds : Rebase.Range r n d b)
    (fits : B.Fits keep.card b) (lease : B.cell keep.card+5+(keep.card+r+r)≤ptr y keep.card)
    (cell : B.cell keep.card+5+(keep.card+r+r)<2^b)
    (width : ptr (B.tier (q+25)) keep.card<2^b)
    (hi : ptr (SortedStep.slot B+3) keep.card<2^b)
    (textCold : (Cold.code q g h 8).span<2^b)
    (txt : (Register.Generic.Echo.period B (Register.Generic.highProbe setup left right)).span<2^b)
    (pop : ∀ u : WMI.Cost.Wide.Semantic.Phase m,
      Register.Generic.Populate B (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) (columnEquiv lab)
        (lengthBits r n d-(i+1)) u populate A
        (Register.Generic.Echo.Guard B 0 (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) u))
    (search : ∀ {u s book perm f}, u.q.cut=cut → Leaf B m lab hb y j u s book perm f →
      Register.Generic.Echo.Guard B 0 (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) u perm book s →
      Register.Generic.HighWork B (VBank.Z B r keep.card 0 perm) u s setup left right y K) :
    Hooks B m lab o hb cut y j (Register.Generic.initialPrep B populate y j)
      (Register.Generic.Echo.lap B (Register.Generic.highProbe setup left right) (.seq (Register.Generic.rearrange B) populate) y j)
      (fun u T ord s=>u.q.cut=cut ∧ Register.Generic.Echo.Guard B 0 (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) u ord T s)
      (A+((cost B.reserve y j .boot+ResetMask.length r (keep.card+r):ℕ):ℝ))
      (Resident.admin B r keep.card y j) K
      (Resident.unitFee B r keep.card 0+ReverseMirror.Place.syncFee B r)
      (Resident.fullFee B r keep.card 0+ReverseMirror.rebuildFee q h r (Seed.cols r keep.card) 0)
      (Register.Generic.reload B r keep.card b y j ((Register.Generic.arrangeCost B r keep.card:ℝ)+A)) := by
  let k := keep.card
  have lanes : 2^0≤keep.card+2 := by omega
  have cell' : B.cell keep.card<2^b := by omega
  refine ⟨?_,?_,?_⟩
  · intro s U pin retain
    have E : (compactBook (Wide.next m) lab).Empty := fun _=>rfl
    obtain ⟨v,c,run,bill,V,W,good,empty⟩ :=
      Register.Generic.arrangeFirst U E (pop _) cell
        (fun G H=>Register.Generic.Echo.hold lanes cell'.le G H)
    have N := W.pins pin U.live.axes.room.old cell'
    have F := Register.Generic.Strand.trans retain W.strand
    exact ⟨v,c,run,bill,⟨_,identityOrder r k,_,V,empty,N,F,⟨rfl,good⟩⟩⟩
  · intro u z count s cap es Live hit
    obtain ⟨book,perm,f,P,num,pin,retain,line,G⟩ := Live
    obtain ⟨D,space,charge⟩ := Register.Generic.high_offer P lease lanes (search line P G) hit.1
    obtain ⟨T,t,c,E,P',W,G',v,debit,paid⟩ :=
      Register.Generic.Echo.onHit P G D space fits bounds budget.length width lanes txt hit charge num
        (.seq (Register.Generic.rearrange B) populate)
    have N := W.pins pin P.live.axes.room.old cell'
    have F := Register.Generic.Strand.trans retain W.strand
    exact ⟨t,c,E,⟨T,perm,_,P',v,N,F,hit.cut_eq.trans line,G'⟩,debit,paid⟩
  · intro u z count s cap es Live miss _
    obtain ⟨book,perm,f,P,num,pin,retain,line,G⟩ := Live
    obtain ⟨D,space,charge⟩ := Register.Generic.high_offer P lease lanes (search line P G) miss.1
    obtain ⟨ord,T,t,c,E,P',W,G',v,_,paid⟩ :=
      Register.Generic.Echo.onMiss P D space fits bounds budget.length width txt
        (Budget.weights m ha) miss charge (Register.Generic.arrangeWith P.stamp miss hi textCold (pop z))
        (fun G H=>Register.Generic.Echo.hold lanes cell'.le G H)
    have N := W.pins pin P.live.axes.room.old cell'
    have F := Register.Generic.Strand.trans retain W.strand
    exact ⟨t,c,E,⟨T,ord,_,P',v,N,F,miss.cut_eq.trans line,G'⟩,paid⟩

end
end WMI.Cost.WideOuter.Reduced.Lifecycle



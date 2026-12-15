import WMI.CostReducedCycle
import WMI.GXCompactOffer
import WMI.GXCompactReload

/-! Bind the compact controller to the actual parser, mirrored queue,
edit, reprice and repair commands. Only the frozen-order supplier
and native search-launch certificates remain in the interface. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link WMI.Search
open WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.PivotCache.Twin.OuterPins WMI.PivotCache.ScaleLoop WMI.StepTranspose
open WMI.Cost (L)
open WMI.PivotCache.Bank
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h cut y j : ℕ} {a : Problem F r n}
variable {o : State b} {e : F ≃ Fin q} {η ρ rate K A A₀ : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)}
variable {setup left right arrange reorder : Cmd}
local instance decEqNativeHooks : DecidableEq F := Classical.decEq F
variable {good : OrderGuard m b}

abbrev Leaf (B : Twin.Engines e η g h) (m : Current a keep d (i+1))
    (lab : Fin keep.card ≃ Kept keep) (_hb : 1<b) (y j : ℕ)
    (u : WMI.Cost.Wide.Semantic.Phase m) (s : State b)
    (T : Twin.Book F r keep.card) (perm : Shift r keep.card)
    (f : WMI.GX.Net.V (Kept keep ⊕ Fin r) r→Bool) :=
  Register.Generic.Page B 0 (show 2^0≤b from Nat.le_of_lt _hb) (seedEquiv lab) (columnEquiv lab)
    perm (lengthBits r n d-(i+1)) y j f u T s

variable {hb : 1<b}

theorem native_hooks
    (ha : a.admissible d) (budget : Budget m) (bounds : Rebase.Range r n d b)
    (fits : B.Fits keep.card b) (lease : B.cell keep.card+5+(keep.card+r+r)≤ptr y keep.card)
    (cell : B.cell keep.card<2^b) (width : ptr (B.tier (q+25)) keep.card<2^b)
    (txt : (VBank.period B (online 8 setup left right)).span<2^b)
    (first : ∀ {s}, Leaf B m lab hb y j (compactBoot (Wide.next m) lab cut) s
        (compactBook (Wide.next m) lab) (identityOrder r keep.card) (fun _=>false) →
      Image o s (B.cell keep.card) → Strand B r keep.card o s →
      ∃ t c, Exec arrange s c t ∧ (c:ℝ)≤A₀ ∧
        Active B m lab o hb y j good (compactBoot (Wide.next m) lab cut) 0 t)
    (search : ∀ {u s book perm f}, Leaf B m lab hb y j u s book perm f →
      good u book perm s →
      Register.Generic.SearchWork B (VBank.Z B r keep.card 0 perm) u s setup left right y K)
    (onHit : ∀ {u z s t book book' perm f f' cap es},
      Leaf B m lab hb y j u s book perm f →
      Leaf B m lab hb y j z t book' perm f' →
      u.Commit z cap es → Register.Generic.Wall B keep.card r s t →
      good u book perm s → good z book' perm t)
    (onMiss : ∀ {u z s book perm f cap es}, Leaf B m lab hb y j u s book perm f →
      u.Restart z cap es → good u book perm s →
      Register.Generic.Arrange B (by omega : 2^0≤b) (seedEquiv lab) (columnEquiv lab)
        perm z book.clear reorder A (fun ord T v=>good z T ord v))
    (afterMask : ∀ {u ord T w v}, good u T ord w →
      (∀ x : Word b, x.val<B.cell keep.card+4 ∨
        B.cell keep.card+5+(keep.card+r+r)≤x.val → v.mem x=w.mem x) → good u T ord v)
 :
    Hooks B m lab o hb cut y j arrange (Register.Generic.lap B (online 8 setup left right) reorder y j)
      good A₀ (Resident.admin B r keep.card y j) K
      (Resident.unitFee B r keep.card 0) (Resident.fullFee B r keep.card 0)
      (Register.Generic.reload B r keep.card b y j A) := by
  refine ⟨first,?_,?_⟩
  · intro u z k s cap es Live hit
    obtain ⟨book,perm,f,P,num,pin,retain,G⟩ := Live
    have lanes : 2^0≤keep.card+2 := by omega
    obtain ⟨D,space,charge⟩ := Register.Generic.offer P lease lanes (search P G) hit.1
    obtain ⟨T,t,c,E,P',W,v,debit,paid⟩ :=
      Register.Generic.onHit P D space fits bounds budget.length width lanes txt hit charge num reorder
    have N := W.fence.pins pin P.live.axes.room.old cell
    have frame := Register.Generic.Strand.trans retain W.fence.strand
    exact ⟨t,c,E,⟨T,perm,_,P',v,N,frame,onHit P P' hit W G⟩,debit,paid⟩
  · intro u z k s cap es Live miss _
    obtain ⟨book,perm,f,P,num,pin,retain,G⟩ := Live
    have lanes : 2^0≤keep.card+2 := by omega
    obtain ⟨D,space,charge⟩ := Register.Generic.offer P lease lanes (search P G) miss.1
    obtain ⟨ord,T,t,c,E,P',W,G',v,_,paid⟩ :=
      Register.Generic.onMiss P D space fits bounds budget.length width txt
        (Budget.weights m ha) miss charge (onMiss P miss G) (fun g f=>afterMask g f)
    have N := W.pins pin P.live.axes.room.old cell
    have frame := Register.Generic.Strand.trans retain W.strand
    exact ⟨t,c,E,⟨T,ord,_,P',v,N,frame,G'⟩,paid⟩

end
end WMI.Cost.WideOuter.Reduced.Lifecycle


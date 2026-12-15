import WMI.PivotTwinDualBoundary
import WMI.PivotTwinDualPrepare
import WMI.CostReducedMarkPulse

/-! Connect the actual accepted search suffix to both numerical images.
The active-slot pulse happens after journal capture and before the
parser; its only changed cells are the active-mask slice. -/
namespace WMI.PivotCache.TwinDual.Generic
open WMI.PivotCache.TwinDual
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
open WMI.PivotCache.Seed WMI.PivotCache.Twin.Journal WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {E F : Type} [Field F] {b q r n H g h d i cap : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {Z : Layout r n} {hb : 2^H≤b}
  {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {u u' : Stage c E E}
  {σ : E ≃ Fin (n+r)} {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)}
  {es : List Event} {probe : Cmd}

variable [DecidableEq F] [DecidableEq E]

def preparationFee (D : Delivery (n:=n) P probe s u) :=
  D.budget + P.reserve + 47 + (P.reserve+16+18*(answer (u.liveEntry D.lo).tape).length)

def parserFee (D : Delivery (n:=n) P probe s u) :=
  preparationFee D + (24*(answer (u.liveEntry D.lo).tape).length+16)

structure Reserved (D : Delivery (n:=n) P probe s u) (Z : Layout r n) (H : ℕ) : Prop where
  below : stop Z q H≤P.cell n
  marks : maskStart P n+(n+r+r)≤D.first

def Retained (D : Delivery (n:=n) P probe s u) (Z : Layout r n) (H : ℕ) (t : State b) :=
  (∀ a : Word b, a.val<Seed.limit r n → t.mem a=s.mem a) ∧
  (∀ a : Word b, stop Z q H≤a.val → a.val<D.first →
    (a.val≤P.cell n ∨ P.cell n+4≤a.val) →
    (a.val<maskStart P n ∨ maskStart P n+(n+r+r)≤a.val) → t.mem a=s.mem a)

theorem prepared (I : Present P Z B s H hb)
    (C : Twin.Aligned π σ σ B u)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H)
    (old : WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) s (maskStart P n) u) (run : u.dispatch=some (cap,es)) :
    ∃ v k, Exec (capsule P probe) s k v ∧ k≤preparationFee D ∧
      Present P Z B v H hb ∧ Ticket D v ∧
      Parser.Input v D.tape D.queue (answer (u.liveEntry D.lo).tape) ∧
      v.reg 100=word b (SlotsInit.index false r n) ∧ v.reg 102=word b r ∧
      v.reg 178=word b (SlotsInit.inv false r n) ∧ v.reg 179=word b (SlotsInit.inv true r n) ∧
      Retained D Z H v ∧ (∀ z, u.Commit z cap es → WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) v (maskStart P n) z) := by
  obtain ⟨y,a,capt,ca,tick,inp,fr,args,row,lhs,rhs⟩ := D.rawStage I.rows I.cols
  have before := S.below.trans (by have := D.room;omega : P.cell n≤D.first)
  have preI := keep_below I (fun z hz => fr z (hz.trans_le before) (Or.inl (hz.le.trans S.below)))
  have maddr : SlotsInit.stop r n≤maskStart P n :=
    I.room.slots_low.trans (S.below.trans (Nat.le_add_right _ _))
  obtain ⟨Lm,Rm⟩ := WMI.PivotCache.Rebase.Mark.Generic.maps C (fun z => (preI.one z).labels) maddr
  have hD := D.bounds
  have fit : maskStart P n+(n+r+r)≤2^b := S.marks.trans (hD.1.trans
    ((Nat.le_add_right _ _).trans hD.2.le))
  have prev : WMI.PivotCache.Rebase.Mark.Generic.Image (σ:=σ) y (maskStart P n) u := old.frame fit
    (fun z lo hi => fr z (hi.trans_le S.marks) (Or.inr (by unfold maskStart at lo;omega)))
  obtain ⟨v,j,pl,cb,ff,regs,Ti,Iv,mark⟩ := WMI.PivotCache.Rebase.Mark.Generic.pulse D preI.cols row lhs rhs inp S.marks I.room.old.pos run Lm Rm tick prev
  have wrk : Present P Z B v H hb := keep_below preI
    (fun z h => ff z (Or.inl (h.trans_le (S.below.trans (Nat.le_add_right _ _)))))
  refine ⟨v,a+j,.seq capt pl,?_,wrk,Ti,Iv,(regs 100 (by decide) (by decide) (by decide)).trans args,
    (regs 102 (by decide) (by decide) (by decide)).trans row,
    (regs 178 (by decide) (by decide) (by decide)).trans lhs,
    (regs 179 (by decide) (by decide) (by decide)).trans rhs,?_,mark⟩
  · unfold preparationFee
    omega
  · refine ⟨?_,?_⟩
    · intro a h
      have inner : Seed.limit r n≤SlotsInit.stop r n := by
        obtain ⟨a,b⟩ := SlotsInit.bounds false r n
        omega
      have lim := inner.trans I.room.slots_low
      have gap := h.trans_le (lim.trans S.below)
      exact (ff a (Or.inl (gap.trans_le (Nat.le_add_right _ _)))).trans
        (fr a (h.trans_le (lim.trans before)) (Or.inl gap.le))
    · intro a _ h j m
      exact (ff a m).trans (fr a h j)


end WMI.PivotCache.TwinDual.Generic

import WMI.CostReducedArmBudget
import WMI.CostReducedWarmPinned
import WMI.CostReducedReport
import WMI.CostWideEnough
import WMI.GXInvoice

/-! Physical decision of each compact digit's startup and last marshal.
The branch tests the actual low header against the counted high profile.
The abstract boundary of the inner GX digit is not part of these gates. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed WMI.Packed.Walk
open WMI.GX WMI.GX.Net.Priority WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F] {q b r n g h d i P G cut : ℕ} {a : Problem F r n}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {s t : State b} {e : F ≃ Fin q} {η : ℝ} {B : Twin.Engines e η g h}
variable {m : Current a keep d i}

def selector : List Op := [.lit 248 1,.load 249 248,.load 250 191,.alu .eq 248 249 250]
def coldBody (B : Twin.Engines e η g h) := Cmd.seq initialCode (armFirst B)
def warmBody (B : Twin.Engines e η g h) := Cmd.seq Reset.code (armWarm B)
def startup (B : Twin.Engines e η g h) := Cmd.seq (block selector) (.branch 248 (warmBody B) (coldBody B))
def atEnd : Cmd := .branch 190 (block []) marshal

theorem select_word {old : ℕ} (H : Profile s P lab) (h₁ : s.mem (word b 1)=word b old) (hn : old<2^b) :
    (execute selector s).reg 248=word b (if old=keep.card then 1 else 0) := by
  have := H.fit
  change Bin.eval .eq (s.mem (word b 1)) (s.mem (s.reg 191))=_
  rw [h₁,H.load,H.count,Bin.eval,word_exact hn,word_exact (by omega : keep.card<2^b)]

omit [Field F] in
theorem selector_retains (I : Located.Image s e a d P G lab) :
    Located.Image (execute selector s) e a d P G lab :=
  ⟨⟨I.data.profile,I.data.h₀,I.data.h₁,I.data.count,I.data.obj,I.data.dummy,I.data.left,I.data.right⟩,
    I.room,I.small,I.profile,I.columns⟩

omit [Field F] in
theorem selector_cold (I : Located.Image s e a d P G lab) (small : keep.card<n) :
    (execute selector s).reg 248=word b 0 ∧
      Located.Image (execute selector s) e a d P G lab ∧
      (execute selector s).reg 210=s.reg 210 ∧ (execute selector s).reg 190=s.reg 190 := by
  have hN : n<2^b := by have := I.room.original;have := I.room.profile;have := I.room.endFit;unfold scratch right left at *;omega
  exact ⟨by rw [select_word (initial_profile I) I.data.h₁ hN,ite_eq_right (by omega)],selector_retains I,rfl,rfl⟩

theorem selector_warm (hb : 1<b) (I : Profile s P lab) (h₁ : s.mem (word b 1)=word b keep.card) :
    (execute selector s).reg 248≠word b 0 := by
  have f := I.fit
  rw [select_word I h₁ (by omega),ite_eq_left rfl]
  exact wNonzero (hb.trans Nat.lt_two_pow_self) (by decide)

theorem stop_now {m : Current a keep d 0}
    (I : Profile s P lab) (Z : Reported s m lab) (hr : 0<r)
    (low : lowProfile r+1+keep.card≤P) (fit : Slots.base r keep.card+10*r<2^b)
    (h₀ : s.mem (word b 0)=word b r) (h₁ : s.mem (word b 1)=word b keep.card)
    (counter : s.reg 190=word b 0) :
    ∃ t, Exec atEnd s (marshalTicks keep.card+1) t ∧ t.reg 190=word b 0 ∧
      LiftOutput.Input t (lowProfile r) (lowBasis r keep.card) (WideImage.label lab) (WideImage.basis lab m.b) ∧
      LiftOutput.Room b r keep.card (lowProfile r) (lowBasis r keep.card) := by
  obtain ⟨t,E,W,R⟩ := terminal_ready I hr low fit h₀ h₁ Z.left
  exact ⟨t,by rw [Nat.add_comm];exact .no counter E,
    (Rows.saved E 190 (by decide)).trans counter,W,R⟩

omit [Field F] in
theorem stay_live (counter : s.reg 190≠word b 0) :
    Exec atEnd s 2 s := .yes counter (block_exec [] s)

theorem compact_invoice [DecidableEq F] {m : Current a keep d (i+1)}
    {out : WMI.Cost.Wide.Semantic.Phase m} {tape} (J : (compactBoot (Wide.next m) lab cut).Journey tape out)
    (hr : 0<r) (full : out.state.deficit=0) :
    ∃ R : Wide.Round m, R.finish=close m out full ∧
      (compactBoot (Wide.next m) lab cut).Paid tape out full (WMI.Cost.Wide.Semantic.charges R) := by
  have count : (compactLabels (r:=r) lab).length=keep.card+r := by simp [compactLabels]
  obtain ⟨D,h⟩ := J.invoice hr (Nat.le_add_left _ _) count full (Stage.Debit.canonical hr)
  let R : Wide.Round m := ⟨D.steps,D.paths,D.aligned,D.buffers⟩
  refine ⟨R,?_,h⟩
  have eq : R.steps.perfect=out.q.hp.finish full := h.2.1
  unfold Wide.Round.finish close
  rw [← eq]
  congr

end
end WMI.Cost.WideOuter.Reduced.Lifecycle

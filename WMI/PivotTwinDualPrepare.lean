import WMI.PivotTwinDualBoundary
import WMI.PivotMarkPulse

/-! Connect the actual accepted search suffix to both numerical images.
The active-slot pulse happens after journal capture and before the
parser; its only changed cells are the active-mask slice. -/
namespace WMI.PivotCache.TwinDual
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut
open WMI.PivotCache.Seed WMI.PivotCache.Twin.Journal WMI.PivotCache.Rebase
open WMI.PivotCache.Twin (Engines side Book)
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] {b q r n H g h d i cap : ℕ}
  {s t : State b} {e : F ≃ Fin q} {B : Book F r n} {η : ℝ}
  {P : Engines e η g h} {Z : Layout r n} {hb : 2^H≤b}
  {raw : Problem F r n} {M : Cost.Trace.Match raw d (i+1)} {u u' : Solver.Phase M}
  {es : List Event} {probe : Cmd}

theorem Room.slots_low (R : Room P Z H b) :
    SlotsInit.stop r n≤stop Z q H :=
  ((R.old.low false).trans (R.bankOrder false)).trans (R.bankStop false)

theorem keep_below (I : Present P Z B s H hb)
    (fr : ∀ a : Word b, a.val<stop Z q H → t.mem a=s.mem a) : Present P Z B t H hb := by
  have R := I.room
  have low : start g h n false≤stop Z q H := (R.bankOrder false).trans (R.bankStop false)
  have hi := R.fit
  have positive := (R.old.header.trans_le ((Nat.le_add_right _ _).trans R.slots_low))
  have good : 1<2^b := by omega
  refine ⟨R,?_,?_,?_,?_⟩
  · rw [fr _ (by rw [word_exact (by omega)];omega)]; exact I.rows
  · unfold Bank.Header at *
    rw [fr _ (by rw [word_exact good];omega)]; exact I.cols
  · intro x
    have h := R.keyhigh
    have room := h.trans low
    have w₀ := word_exact (b:=b) (show Z.keys+(if x then 2 else 0)<2^b by cases x <;> simp <;> omega)
    have w₁ := word_exact (b:=b) (show Z.keys+(if x then 2 else 0)+1<2^b by cases x <;> simp <;> omega)
    refine ⟨?_,?_⟩
    · rw [fr _ (by rw [w₀];cases x <;> simp <;> omega)];exact (I.keys x).1
    · rw [fr _ (by rw [w₁];cases x <;> simp <;> omega)];exact (I.keys x).2
  · intro x
    apply R.one_mem (I.one x)
    intro a h
    apply fr
    rcases h with h|h|h|h
    · have n := (SlotsInit.bounds x r n).2
      have l := R.slots_low
      unfold SlotsInit.inv at h
      omega
    · exact h.2.trans_le (R.bankStop x)
    · exact h.2.trans_le (R.revStop x)
    · exact h.2.trans_le low

theorem parser_bank {L E : Type} {x : Bool} {queue : ℕ} {σ : L ≃ Fin (n+r)}
    {π : E ≃ Fin (Seed.cols r n)} {z : WMI.GX.Layout E L F r} {tag : E→ℕ}
    (I : Present P Z B s H hb) (fit : stop Z q H≤queue)
    (C : Twin.View π σ (B.layout x) z) (tags : ∀ i, tag i=(π i).val) :
    Parser.Bank s (SlotsInit.inv x r n) queue (tag ∘ z.basic) (tag ∘ z.free) σ := by
  have low : SlotsInit.inv x r n+Seed.cols r n≤queue := by
    have h := (SlotsInit.bounds x r n).2.trans (I.room.slots_low.trans fit)
    unfold SlotsInit.inv
    omega
  exact Parser.Bank.of_labels (I.one x).labels low
    (fun i => (congrArg Fin.val (C.basic i)).trans (tags _).symm)
    (fun j => (congrArg Fin.val (C.free j)).trans (tags _).symm)

variable [DecidableEq F]

def maskStart (P : Engines e η g h) (n : ℕ) := P.cell n+5

def capsule (P : Engines e η g h) (probe : Cmd) :=
  Cmd.seq (.seq probe (capture P)) (WMI.PivotCache.Rebase.Mark.code P.reserve)

/-- The preliminary tape pass is a real instruction stream. Its charge
is separate from the parser and from both numerical histories. -/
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
    (C : Twin.Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B u)
    (D : Delivery (n:=n) P probe s u) (S : Reserved D Z H)
    (old : WMI.PivotCache.Rebase.Mark.Image s (maskStart P n) u) (run : u.dispatch=some (cap,es)) :
    ∃ v k, Exec (capsule P probe) s k v ∧ k≤preparationFee D ∧
      Present P Z B v H hb ∧ Ticket D v ∧
      Parser.Input v D.tape D.queue (answer (u.liveEntry D.lo).tape) ∧
      v.reg 100=word b (SlotsInit.index false r n) ∧ v.reg 102=word b r ∧
      v.reg 178=word b (SlotsInit.inv false r n) ∧ v.reg 179=word b (SlotsInit.inv true r n) ∧
      Retained D Z H v ∧ (∀ z, u.Commit z cap es → WMI.PivotCache.Rebase.Mark.Image v (maskStart P n) z) := by
  obtain ⟨y,a,capt,ca,tick,inp,fr,args,row,lhs,rhs⟩ := D.rawStage I.rows I.cols
  have before := S.below.trans (by have := D.room;omega : P.cell n≤D.first)
  have preI := keep_below I (fun z hz => fr z (hz.trans_le before) (Or.inl (hz.le.trans S.below)))
  have maddr : SlotsInit.stop r n≤maskStart P n :=
    I.room.slots_low.trans (S.below.trans (Nat.le_add_right _ _))
  obtain ⟨Lm,Rm⟩ := WMI.PivotCache.Rebase.Mark.maps C (fun z => (preI.one z).labels) maddr
  have hD := D.bounds
  have fit : maskStart P n+(n+r+r)≤2^b := S.marks.trans (hD.1.trans
    ((Nat.le_add_right _ _).trans hD.2.le))
  have prev : WMI.PivotCache.Rebase.Mark.Image y (maskStart P n) u := old.frame fit
    (fun z lo hi => fr z (hi.trans_le S.marks) (Or.inr (by unfold maskStart at lo;omega)))
  obtain ⟨v,j,pl,cb,ff,regs,Ti,Iv,mark⟩ := WMI.PivotCache.Rebase.Mark.pulse D preI.cols row lhs rhs inp S.marks I.room.old.pos run Lm Rm tick prev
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

end WMI.PivotCache.TwinDual

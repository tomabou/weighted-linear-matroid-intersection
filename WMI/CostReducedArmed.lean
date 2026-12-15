import WMI.CostReducedWarmPinned
import WMI.CostReducedArmFirst
import WMI.CostReducedBankPlate

/-! Semantics at the first instruction of a compact signed GX digit.
The exact resident banks, the signed key records, the prepared original
objectives and the wide profile refer to the same retained order. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
open WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F] {q b r n d i g h cut P G : ℕ} {a : Problem F r n}
variable {s t : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Engines e η g h} {m : Current a keep d (i+1)}
variable {D₀ D₁ : Matrix (Fin r) (Kept keep ⊕ Fin r) F} {c : GX.Scale D₀ D₁}
variable {hb : 1≤b}

structure Armed (B : Twin.Engines e η g h) (s : State b) (hb : 1≤b)
    (c : GX.Scale (GX.pad (WMI.TensorPrune.restrict a.left keep)) (GX.pad (WMI.TensorPrune.restrict a.right keep)))
    (P : ℕ) (lab : Fin keep.card ≃ Kept keep) (cut : ℕ) : Prop where
  profile : Profile s P lab
  input : Prepared s e a d lab
  banks : Present B (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) (compactBook c lab) s 0 hb
  keys : Edit.Initial (compactBoot c lab cut) s (First.layout r keep.card).key (fun _=>false)
  weight : ∀ j : Kept keep ⊕ Fin r, s.mem (word b ((First.layout r keep.card).wt+number lab j))=Signed.enc b (c.w j)

theorem armed_low {c : GX.Scale (GX.pad (WMI.TensorPrune.restrict a.left keep))
    (GX.pad (WMI.TensorPrune.restrict a.right keep))}
    (P₀ : Profile t P lab) (U : Prepared s e a d lab)
    (N : Present B (Cold.Enter.layout B r keep.card 0 (identityOrder r keep.card)) (compactBook c lab) t 0 hb)
    (K : Edit.Initial (compactBoot c lab cut) s (First.layout r keep.card).key (fun _=>false))
    (V : ∀ j : Kept keep ⊕ Fin r, s.mem (word b ((First.layout r keep.card).wt+number lab j))=Signed.enc b (c.w j))
    (frame : ∀ z : Word b, z.val<Seed.first r keep.card → t.mem z=s.mem z) :
    Armed (a:=a) (d:=d) B t hb c P lab cut := by
  have F := N.room.fit
  have lo : Seed.first r keep.card≤2^b := by
    have S := N.room.old.low false
    have M := (N.room.bankOrder false).trans (N.room.bankStop false)
    simp only [Twin.side,Bool.false_eq_true,ite_false] at S
    unfold TwinDual.start at M
    simp only [Twin.side,Bool.false_eq_true,ite_false] at M
    unfold SlotsInit.stop Seed.limit Seed.second at S
    omega
  have Pfit : scratch r keep.card+keep.card+r<2^b := by
    have hr := N.room.old.pos
    unfold Seed.first Slots.base at lo;omega
  have keyFit : (First.layout r keep.card).key + 8*(keep.card+r+r)<Seed.first r keep.card := by
    have hr := N.room.old.pos
    simp only [First.layout,Seed.first,Slots.base]
    omega
  refine ⟨P₀,U.frame Pfit (fun z h=>frame z (by unfold Seed.first Slots.base;omega)),N,?_,?_⟩
  · have size : (ordered (compactBoot c lab cut).p (compactLabels lab)).length=2*(keep.card+r+r) := by
      rw [WMI.GX.Net.Physical.Book.Link.size]
      simp [compactLabels]
    unfold Edit.Initial at *
    apply Emit.Old.keep K
    · rw [List.length_map]
      change _+4*(ordered _ (compactLabels lab)).length<_
      rw [size]
      omega
    · intro z _ hz
      rw [List.length_map] at hz
      change z.val < _+4*(ordered _ (compactLabels lab)).length at hz
      rw [size] at hz
      exact frame z (by omega)
  · intro j
    have pos := number_lt (lab:=lab) j
    have addr : (First.layout r keep.card).wt+number lab j<Seed.first r keep.card := by
      simp only [First.layout,Seed.first,Slots.base]
      omega
    rw [frame _ ((Nat.mod_le _ _).trans_lt addr),V j]

theorem Armed.maps {c : GX.Scale (GX.pad (WMI.TensorPrune.restrict a.left keep))
    (GX.pad (WMI.TensorPrune.restrict a.right keep))} (H : Armed (a:=a) (d:=d) B s hb c P lab cut) :
    CompactMaps s r keep.card := fun side => (H.banks.one side).labels

theorem Armed.align {c : GX.Scale (GX.pad (WMI.TensorPrune.restrict a.left keep))
    (GX.pad (WMI.TensorPrune.restrict a.right keep))} (_H : Armed (a:=a) (d:=d) B s hb c P lab cut) :
    Twin.Aligned (seedEquiv lab) (columnEquiv lab) (columnEquiv lab) (compactBook c lab) (compactBoot c lab cut) :=
  compactBook_aligned

theorem afterReset {B₀ : Twin.Book F r keep.card} {perm}
    (H : Present B (Cold.Enter.layout B r keep.card 0 perm) B₀ s 0 hb)
    (A : Fresh s t e lab m) :
    Present B (Cold.Enter.layout B r keep.card 0 perm) B₀ t 0 hb := by
  let R := H.room
  have lo : Slots.base r keep.card+10*r≤SlotsInit.stop r keep.card := by
    unfold SlotsInit.stop Seed.limit Seed.second Seed.first
    omega
  have mem (z : Word b) (h : Slots.base r keep.card+10*r≤z.val) : t.mem z=s.mem z :=
    A.raw.frame z (.inr h)
  have keys (x : Bool) : SlotsInit.stop r keep.card ≤ (Cold.Enter.layout B r keep.card 0 perm).keys+
      (if x then 2 else 0) := R.keylow.trans (Nat.le_add_right _ _)
  have fit : (Cold.Enter.layout B r keep.card 0 perm).keys+4≤2^b :=
    R.keyhigh.trans ((R.bankOrder false).trans ((R.bankStop false).trans R.fit))
  refine ⟨R,A.input.h₀,A.input.h₁,?_,?_⟩
  · intro x
    have X := keys x
    refine ⟨?_,?_⟩
    all_goals
      rw [mem _ (by rw [word_exact (by cases x <;> simp at * <;> omega)];omega)]
      first | exact (H.keys x).1 | exact (H.keys x).2
  · intro x
    apply R.one_mem (H.one x)
    intro z hz
    apply mem z
    rcases hz with ⟨l,u⟩|⟨l,u⟩|⟨l,u⟩|⟨l,u⟩
    · have hh := (SlotsInit.bounds x r keep.card).1
      unfold Seed.limit Seed.second Seed.first at hh
      omega
    · exact lo.trans ((R.old.low x).trans l)
    · exact lo.trans ((R.old.low false).trans ((R.prior x).trans l))
    · exact lo.trans l

end
end WMI.Cost.WideOuter.Reduced

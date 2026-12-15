import WMI.CostReducedGuardedEntry
import WMI.CostReducedBankPlate

/-! One actual compact cold program, from the first signed image
through both native bank builds, inverse positions and transposes. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F] {q b r n g h d cut : ℕ} {a : Problem F r n}
variable {s : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def armFirst (P : Twin.Engines e η g h) : Cmd :=
  .seq (firstPlanes e g h) (.seq dualSetup (guardedEntry P))

def armFirstTicks (P : Twin.Engines e η g h) (r k : ℕ) :=
  firstPlanesTicks q r k g h+(96+12*Seed.cols r k)+
    Cold.Meta.ticks g h (PlaceFixed.edge P)+Cold.fee q r k 0 g h 8+1

theorem armFirst_exec (e : F ≃ Fin q) (g h : ℕ) :
    ∃ cw, ∀ {b r n d} {a : Problem F r n} {keep : Finset (Fin n)}
      {lab : Fin keep.card ≃ Kept keep} (P : Twin.Engines e η g h)
      (ha : a.admissible d) (s : State b) (hb : 1≤b),
      Room P (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) 0 b →
      r≤keep.card → wordBits cw keep.card≤b → SlotsInit.stop r keep.card<2^b →
      keep.card+2<2^b → q≤2^b → (Cold.Enter.code P).span<2^b →
      FirstImage s e a d lab (firstScale a d keep ha) →
      ∃ t cnt, Exec (armFirst P) s cnt t ∧ cnt≤armFirstTicks P r keep.card ∧
        Present P (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card))
          (compactBook (firstScale a d keep ha) lab) t 0 hb ∧
        (∀ w : Word b, w.val<Seed.first r keep.card ∨
          stop (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) q 0≤w.val → t.mem w=s.mem w) ∧
        (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨cw,run⟩ := firstPlanes_exec (η:=η) e g h
  refine ⟨cw,?_⟩
  intro b r n d a keep lab P ha s hb Room rk width fit h₂ field text I
  obtain ⟨v,j,E,J,Z,M,pins⟩ := run P ha s hb Room rk width fit h₂ field I
  obtain ⟨w,l,A,L,Q,W,D,F,save⟩ := dual_bare Z Room
  obtain ⟨t,k,X,K,H,G,keep'⟩ := guardedEntry_exec Q (fun _=>rfl) W D text
  refine ⟨t,j+(l+k),.seq E (.seq A X),by unfold armFirstTicks;omega,H,?_,
    keep'.1.trans (save.1.trans pins.1),keep'.2.1.trans (save.2.1.trans pins.2.1),
    keep'.2.2.trans (save.2.2.trans pins.2.2)⟩
  intro a bound
  have lo : Seed.first r keep.card≤SlotsInit.stop r keep.card := by
    unfold SlotsInit.stop Seed.limit Seed.second;omega
  have bareLo := Room.old.low false
  change SlotsInit.stop r keep.card≤Bank.ptr g keep.card at bareLo
  have bareHi := (Room.bankOrder false).trans (Room.bankStop false)
  have firstHi : PackedBank.ceiling (Bank.ptr h keep.card) q r keep.card 1≤
      stop (Cold.Enter.layout P r keep.card 0 (identityOrder r keep.card)) q 0 :=
    (Nat.le_add_right _ _).trans (Room.bankStop true)
  exact (G _ (bound.imp (fun low=>low.trans_le lo) id)).trans
    ((F _ (bound.imp (fun low=>low.trans_le lo) (fun hi=>bareHi.trans hi))).trans
      (M _ (bound.imp id (fun hi=>firstHi.trans hi))))

end
end WMI.Cost.WideOuter.Reduced

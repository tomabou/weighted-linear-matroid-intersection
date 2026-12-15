import WMI.CostReducedFirstBanks
import WMI.CostReducedPlanes

/-! Cold initialization of the exact scalar-width dual primal pair from
the actual compact signed first image, not from presorted arrays. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
noncomputable section

variable {F : Type} [Field F] {q : ℕ} {η : ℝ}

def firstPlanes (e : F ≃ Fin q) (g h : ℕ) : Cmd :=
  .seq (Seed.code e) (.seq compactMapsCode (planeSetup e g h))

def firstPlanesTicks (q r k g h : ℕ) :=
  ((28*Seed.cols r k+7)*r+25)+(71+24*Seed.cols r k)+planeTicks q r k g h

theorem firstPlanes_exec (e : F ≃ Fin q) (g h : ℕ) :
    ∃ cw, ∀ {b r n d} {a : Problem F r n} {keep : Finset (Fin n)}
      {lab : Fin keep.card ≃ Kept keep} (_P : Twin.Engines e η g h)
      (ha : a.admissible d) (s : State b) (hb : 1≤b),
      TwinDual.Room _P (TwinDual.PlaceFixed.layout _P r keep.card 0 (fun _=>Equiv.refl _)) 0 b →
      r≤keep.card → wordBits cw keep.card≤b → SlotsInit.stop r keep.card<2^b →
      keep.card+2<2^b → q≤2^b → FirstImage s e a d lab (firstScale a d keep ha) →
      ∃ t cnt, Exec (firstPlanes e g h) s cnt t ∧ cnt≤firstPlanesTicks q r keep.card g h ∧
        CanonicalPlanes e (compactBook (firstScale a d keep ha) lab) t hb g h ∧
        (∀ w : Word b, w.val<Seed.first r keep.card ∨ PackedBank.ceiling (Bank.ptr h keep.card) q r keep.card 1≤w.val → t.mem w=s.mem w) ∧
        (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨cw,run⟩ := compactPlanes (η:=η) e g h
  refine ⟨cw,?_⟩
  intro b r n d a keep lab P ha s hb Room rk width fit h₂ hq I
  change Seed.limit r keep.card+4*Seed.cols r keep.card<2^b at fit
  have lowFit : Seed.limit r keep.card<2^b := by omega
  have one : 1<Seed.first r keep.card := by unfold Seed.first Slots.base scratch Cold.right Cold.left;omega
  obtain ⟨v,j,A,Acount,S⟩ := scalar_materialize ha I lowFit hq
  have H₀ : v.mem (word b 0)=word b r :=
    (S.frame _ (.inl ((Nat.mod_le _ _).trans_lt (by omega)))).trans I.raw.input.h₀
  have H₁ : v.mem (word b 1)=word b keep.card :=
    (S.frame _ (.inl ((Nat.mod_le _ _).trans_lt one))).trans I.raw.input.h₁
  obtain ⟨w,l,M,Mcount,maps,mw⟩ := compact_maps H₀ H₁ fit
  have below : 1<Seed.limit r keep.card := by unfold Seed.limit Seed.second;omega
  have header (p : ℕ) (h : p<Seed.limit r keep.card) : w.mem (word b p)=v.mem (word b p) :=
    mw _ (.inl ((Nat.mod_le _ _).trans_lt h))
  let B := compactBook (firstScale a d keep ha) lab
  obtain ⟨t,E,T,mem,save⟩ := run P w B hb width Room
    ((header 0 (by omega)).trans H₀) ((header 1 below).trans H₁) h₂
    (fun _ => rfl) (fun side => by ext i j;simp [B,compactBook,Cache.eval]) maps (fun side i j => by
      have h := Nat.mul_le_mul_right (Seed.cols r keep.card) (Nat.succ_le_of_lt i.isLt)
      have u := j.isLt
      rw [Nat.succ_mul] at h
      have bound : Bank.src side r keep.card+i.val*Seed.cols r keep.card+j.val<Seed.limit r keep.card := by
        unfold Bank.src Seed.limit Seed.second
        cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      rw [header _ bound]
      exact S.complete ha side i j)
  have Space := P.space ha.1 rk
  have Lo := Space.low false
  change Seed.limit r keep.card+4*Seed.cols r keep.card≤Bank.ptr g keep.card at Lo
  have rise := P.low true keep.card
  change Bank.ptr g keep.card≤Bank.ptr h keep.card at rise
  have hi₁ : Bank.ptr h keep.card≤PackedBank.ceiling (Bank.ptr h keep.card) q r keep.card 1 :=
    (Nat.le_add_right _ _).trans (Bank.raw_le _ _ _ _ _)
  have access (z : Word b) (hz : z.val<Seed.first r keep.card ∨ PackedBank.ceiling (Bank.ptr h keep.card) q r keep.card 1≤z.val) :
      t.mem z=s.mem z := by
    have order : Seed.first r keep.card≤Seed.limit r keep.card := by unfold Seed.limit Seed.second;omega
    rw [mem _ (hz.elim (fun l=>.inl (l.trans_le (order.trans (by omega)))) Or.inr),
      mw _ (hz.elim (fun l=>.inl (l.trans_le order)) (fun h=>.inr (Lo.trans (rise.trans (hi₁.trans h))))),
      S.frame _ (hz.elim Or.inl (fun h=>.inr ((by omega : Seed.limit r keep.card≤Bank.ptr g keep.card).trans
        (rise.trans (hi₁.trans h)))))]
  have count : j+(l+planeTicks q r keep.card g h)≤firstPlanesTicks q r keep.card g h := by unfold firstPlanesTicks;omega
  have pin (u : Reg) (h : u=190 ∨ u=191 ∨ u=192) : w.reg u=s.reg u := by
    rw [Rows.saved M u (by rcases h with rfl|rfl|rfl <;> rfl),
      Rows.saved A u (by rcases h with rfl|rfl|rfl <;> rfl)]
  exact ⟨t,_,.seq A (.seq M E),count,T,access,
    save.1.trans (pin _ (.inl rfl)),save.2.1.trans (pin _ (.inr (.inl rfl))),
    save.2.2.trans (pin _ (.inr (.inr rfl)))⟩

end
end WMI.Cost.WideOuter.Reduced

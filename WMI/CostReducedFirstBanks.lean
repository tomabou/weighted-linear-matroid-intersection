import WMI.CostReducedBankTwin
import WMI.CostReducedBankPlate

/-! Cold compact scalar dictionaries, permanent maps and the actual
packed twin share a single fixed command. This is only the first digit
boot; the later dictionaries must be carried, not reconstructed from
the original coordinates. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.GX.Net.Physical.Book.Link
noncomputable section

variable {F : Type} [Field F] {q b r n k g h d cut : ℕ} {a : Problem F r n}
variable {s t : State b} {e : F ≃ Fin q} {η : ℝ}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

def firstBanks (e : F ≃ Fin q) (g h : ℕ) : Cmd :=
  .seq (Seed.code e) (.seq compactMapsCode (twinSetup e g h))

def firstBanksTicks (q r k g h : ℕ) :=
  ((28*Seed.cols r k+7)*r+25)+(71+24*Seed.cols r k)+twinTicks q r k g h

omit [Field F] in
theorem firstBanks_charge (hr : 0<r) (rk : r≤k) :
    firstBanksTicks q r k g h≤
      (500+g+h+6*(72+20*q+4*FieldInit.span q))*(r*k) := by
  have K : 0<k := hr.trans_le rk
  have cols : 0<Seed.cols r k := by unfold Seed.cols;omega
  have h₀ := Mirror.charge (lanes:=logUnit k) q hr cols (Nat.succ_pos _)
  have h₁ : r*Seed.cols r k≤3*(r*k) := by
    rw [show 3*(r*k)=r*(3*k) by ring]
    apply Nat.mul_le_mul_left
    unfold Seed.cols
    omega
  have h₂ := Nat.mul_le_mul_left (72+20*q+4*FieldInit.span q) h₁
  rw [show (72+20*q+4*FieldInit.span q)*(3*(r*k))=3*((72+20*q+4*FieldInit.span q)*(r*k)) by ring] at h₂
  have h₃ : g+h≤(g+h)*(r*k) := Nat.le_mul_of_pos_right (g+h) (Nat.mul_pos hr K)
  have hrk : k≤r*k := by simpa using Nat.mul_le_mul_right k hr
  have hr' : r≤r*k := by simpa using Nat.mul_le_mul_left r K
  have logk := Nat.log2_le_self (k+2)
  have wide : Seed.cols r k≤3*k := by unfold Seed.cols;omega
  have cost : (28*Seed.cols r k+7)*r=28*(r*Seed.cols r k)+7*r := by ring
  have hu := Nat.mul_pos hr K
  unfold firstBanksTicks twinTicks PackedBank.dimTicks PackedBank.ticks
  rw [cost,show 500+g+h=500+(g+h) by omega,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  omega

theorem firstBanks_exec (e : F ≃ Fin q) (g h : ℕ) :
    ∃ cw, ∀ {b r n d} {a : Problem F r n} {keep : Finset (Fin n)}
      {lab : Fin keep.card ≃ Kept keep} (_P : Twin.Engines e η g h)
      (ha : a.admissible d) (s : State b) (hb : logUnit keep.card≤b),
      r≤keep.card → wordBits cw keep.card≤b → SlotsInit.stop r keep.card<2^b →
      keep.card+2<2^b → q≤2^b → FirstImage s e a d lab (firstScale a d keep ha) →
      ∃ t cnt, Exec (firstBanks e g h) s cnt t ∧ cnt≤firstBanksTicks q r keep.card g h ∧
        Twin.Present e (compactBook (firstScale a d keep ha) lab) t hb g h ∧
        (∀ w : Word b, w.val<Seed.first r keep.card ∨ Twin.endOf q r keep.card h≤w.val → t.mem w=s.mem w) ∧
        (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨cw,run⟩ := compactTwin (η:=η) e g h
  refine ⟨cw,?_⟩
  intro b r n d a keep lab P ha s hb rk width fit h₂ hq I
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
  obtain ⟨t,E,T,mem,save⟩ := run P w B hb width ha.1 rk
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
  have hi₀ := Space.gap
  have rise := P.low true keep.card
  change Bank.ptr g keep.card≤Bank.ptr h keep.card at rise
  have hi₁ : Bank.ptr h keep.card≤Twin.endOf q r keep.card h :=
    (Nat.le_add_right _ _).trans (Bank.raw_le _ _ _ _ _)
  have access (z : Word b) (hz : z.val<Seed.first r keep.card ∨ Twin.endOf q r keep.card h≤z.val) :
      t.mem z=s.mem z := by
    have order : Seed.first r keep.card≤Seed.limit r keep.card := by unfold Seed.limit Seed.second;omega
    rw [mem _ (hz.elim (fun l=>.inl (l.trans_le (order.trans (by omega)))) Or.inr),
      mw _ (hz.elim (fun l=>.inl (l.trans_le order)) (fun h=>.inr (Lo.trans (rise.trans (hi₁.trans h))))),
      S.frame _ (hz.elim Or.inl (fun h=>.inr ((by omega : Seed.limit r keep.card≤Bank.ptr g keep.card).trans
        (rise.trans (hi₁.trans h)))))]
  have count : j+(l+twinTicks q r keep.card g h)≤firstBanksTicks q r keep.card g h := by unfold firstBanksTicks;omega
  have pin (u : Reg) (h : u=190 ∨ u=191 ∨ u=192) : w.reg u=s.reg u := by
    rw [Rows.saved M u (by rcases h with rfl|rfl|rfl <;> rfl),
      Rows.saved A u (by rcases h with rfl|rfl|rfl <;> rfl)]
  exact ⟨t,_,.seq A (.seq M E),count,T,access,
    save.1.trans (pin _ (.inl rfl)),save.2.1.trans (pin _ (.inr (.inl rfl))),
    save.2.2.trans (pin _ (.inr (.inr rfl)))⟩

end
end WMI.Cost.WideOuter.Reduced

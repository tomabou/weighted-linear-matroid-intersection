import WMI.CostReducedPlanes
import WMI.CostReducedCarry
import WMI.PivotRebaseBank

/-! Physical transition to fresh compact singleton columns at scalar
width one. The ordinary dictionary columns are kept from the actual
canonicalized closing bank, not reconstructed from input. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.PivotCache.TwinDual
noncomputable section

variable {F : Type} [Field F] {q b r n g h d i : ℕ} {a : Problem F r n}
variable {s : State b} {e : F ≃ Fin q} {η : ℝ} {P : Twin.Engines e η g h}
variable {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
variable {B : Twin.Book F r keep.card} {hb : 1≤b} {m : Current a keep d (i+1)}

def planeRebase (e : F ≃ Fin q) (g h : ℕ) :=
  Cmd.seq (Rebase.bank e g) (.seq (Rebase.bank e h) compactMapsCode)

theorem planeRebase_exec
    (A : CanonicalPlanes e B s hb g h)
    (R : Room P (PlaceFixed.layout P r keep.card 0 (fun _=>Equiv.refl _)) 0 b)
    (H : ∀ x, Rebase.Seeded (B.cache x) (compactDictionary (Wide.next m) lab x))
    (hq : q≤b) (hb' : 1<b) (fit : SlotsInit.stop r keep.card<2^b) :
    ∃ t cnt, Exec (planeRebase e g h) s cnt t ∧ cnt≤(Rebase.cost q g h+4)*(r*keep.card) ∧
      CanonicalPlanes e (compactBook (Wide.next m) lab) t hb g h ∧
      (∀ z : Word b, z.val<Seed.limit r keep.card ∨
        PackedBank.ceiling (Bank.ptr h keep.card) q r keep.card 1≤z.val → t.mem z=s.mem z) := by
  have hr := R.old.pos
  have hk := R.old.rank
  have clear : Seed.cols r keep.card<2^b := by unfold SlotsInit.stop at fit;omega
  have low₀ := R.old.low false
  have low₁ := R.old.low true
  change SlotsInit.stop r keep.card≤Bank.ptr g keep.card at low₀
  change SlotsInit.stop r keep.card≤Bank.ptr h keep.card at low₁
  have gap : PackedBank.ceiling (Bank.ptr g keep.card) q r keep.card 1 ≤ Bank.ptr h keep.card :=
    (Nat.le_add_right _ _).trans R.nativeGap
  have high : Bank.ptr h keep.card≤PackedBank.ceiling (Bank.ptr h keep.card) q r keep.card 1 :=
    (Nat.le_add_right _ _).trans (Bank.raw_le _ _ _ _ _)
  have rise := P.low true keep.card
  change Bank.ptr g keep.card≤Bank.ptr h keep.card at rise
  have lo : Seed.limit r keep.card ≤ SlotsInit.stop r keep.card := Nat.le_add_right _ _
  have one := R.old.header
  have U (z : ℕ) (hz : z≤1) (x : Bool) : (word b z).val<Bank.ptr (Twin.side g h x) keep.card :=
    (Nat.mod_le _ _).trans_lt ((hz.trans_lt one).trans_le (lo.trans (R.old.low x)))
  obtain ⟨v,J,L,F⟩ := Rebase.rebased (A.planes false) A.cols hq hb' clear (compact_freshId false m) (H false)
  have hv : Bank.Header v keep.card := (F _ (.inl (U 1 (by decide) false))).trans A.cols
  have Av := (A.planes true).frame (t:=v) (fun z zl _=>F _ (.inr (gap.trans zl)))
  obtain ⟨w,K,Q,G⟩ := Rebase.rebased Av hv hq hb' clear (compact_freshId true m) (H true)
  have hw₀ : w.mem (word b 0)=word b r :=
    (G _ (.inl (U 0 (by decide) true))).trans ((F _ (.inl (U 0 (by decide) false))).trans A.rows)
  have hw₁ : Bank.Header w keep.card := (G _ (.inl (U 1 le_rfl true))).trans hv
  obtain ⟨t,j,E,J',M,N⟩ := compact_maps hw₀ hw₁ fit
  have count : Rebase.bankTicks q r keep.card 1 g+(Rebase.bankTicks q r keep.card 1 h+j) ≤
      (Rebase.cost q g h+4)*(r*keep.card) := by
    have a := Rebase.bound q g hr hk 1
    have b := Rebase.bound q h hr hk 1
    have c : 71+24*Seed.cols r keep.card≤146*(r*keep.card) := by
      have h₀ := Nat.mul_pos hr (hr.trans_le hk)
      have hn : keep.card≤r*keep.card := by simpa using Nat.mul_le_mul_right keep.card hr
      have C : Seed.cols r keep.card≤3*keep.card := by unfold Seed.cols;omega
      -- The native exact cost 70+24c is one below the general header lemma.
      -- One extra constant word per bank is harmless and paid below.
      omega
    unfold Rebase.cost
    rw [show 376+28*q+2*g+2*h+4=(117+14*q+2*g)+(117+14*q+2*h)+146 by omega,
      Nat.add_mul,Nat.add_mul]
    omega
  have allframe (z : Word b) (hz : z.val<Seed.limit r keep.card ∨ PackedBank.ceiling (Bank.ptr h keep.card) q r keep.card 1≤z.val) :
      t.mem z=s.mem z := by
    rw [N _ (hz.imp id (fun e=>(low₁.trans (high.trans e)))),
      G _ (hz.imp (fun e=>e.trans_le (lo.trans low₁)) id),
      F _ (hz.imp (fun e=>e.trans_le (lo.trans low₀)) (fun e=>gap.trans (high.trans e)))]
  refine ⟨t,_,.seq J (.seq K E),count,⟨?_,?_,?_,M,?_⟩,allframe⟩
  · rw [allframe _ (.inl ((Nat.mod_le _ _).trans_lt (by omega))),A.rows]
  · unfold Bank.Header
    rw [allframe _ (.inl ((Nat.mod_le _ _).trans_lt one)),A.cols]
  · intro x
    cases x
    · apply L.frame
      intro z lo hi
      exact (N _ (.inr (low₀.trans lo))).trans (G _ (.inl (hi.trans_le gap)))
    · exact Q.frame (fun z lo _ => N _ (.inr (low₁.trans lo)))
  · intro x
    ext i j
    simp [compactBook,Cache.eval]

end
end WMI.Cost.WideOuter.Reduced

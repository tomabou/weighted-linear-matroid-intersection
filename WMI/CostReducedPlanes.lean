import WMI.CostReducedBankTwin
import WMI.TwinDualPlace

/-! Real lane width 1 primal planes for the very-wide compact branch.
The physical column order here is canonical; sorted later epochs must
consume native rebucket/scatter rather than change a ghost permutation. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Wide WMI.PivotCache WMI.Packed
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority
noncomputable section
variable {F : Type} [Field F] {q b r n k g h d cut : ℕ} {a : Problem F r n}
variable {s t : State b} {e : F ≃ Fin q} {η : ℝ}

def laneOne : List Op := [.lit 195 1]
def planeSetup (e : F ≃ Fin q) (g h : ℕ) :=
  Cmd.seq (.seq (PackedBank.dimensions g h) (block laneOne))
    (.seq (PackedBank.setup e false) (PackedBank.setup e true))
def planeTicks (q r k g h : ℕ) :=
  (PackedBank.dimTicks g h k+1)+(PackedBank.ticks q r k 1 + PackedBank.ticks q r k 1)

structure CanonicalPlanes (e : F ≃ Fin q) (B : Twin.Book F r k) (s : State b)
    (hb : 1≤b) (g h : ℕ) : Prop where
  rows : s.mem (word b 0)=word b r
  cols : Bank.Header s k
  planes : ∀ side, Bank.Suspended e (B.cache side) s (Nat.zero_lt_succ 0) hb (Twin.side g h side) k
  labels : ∀ side, Labels.Image s (SlotsInit.index side r k) (SlotsInit.inv side r k) (B.layout side).labels
  eval : ∀ side, (B.cache side).eval=(B.layout side).A

theorem compactPlanes (e : F ≃ Fin q) (g h : ℕ) :
    ∃ cw, ∀ {b r k} (_P : Twin.Engines e η g h) (s : State b) (B : Twin.Book F r k)
      (hb : 1≤b), wordBits cw k≤b →
      TwinDual.Room _P (TwinDual.PlaceFixed.layout _P r k 0 (fun _=>Equiv.refl _)) 0 b →
      s.mem (word b 0)=word b r → s.mem (word b 1)=word b k → k+2<2^b →
      (∀ side, (B.cache side).history.length=0) →
      (∀ side, (B.cache side).eval=(B.layout side).A) →
      (∀ side, Labels.Image s (SlotsInit.index side r k) (SlotsInit.inv side r k) (B.layout side).labels) →
      (∀ side i j, s.mem (word b (Bank.src side r k+i.val*Seed.cols r k+j.val))=Word.enc e b ((B.cache side).base i j)) →
      ∃ t, Exec (planeSetup e g h) s (planeTicks q r k g h) t ∧ CanonicalPlanes e B t hb g h ∧
        (∀ w : Word b, w.val<Bank.ptr g k ∨ PackedBank.ceiling (Bank.ptr h k) q r k 1≤w.val → t.mem w=s.mem w) ∧
        (t.reg 190=s.reg 190 ∧ t.reg 191=s.reg 191 ∧ t.reg 192=s.reg 192) := by
  obtain ⟨cw,run⟩ := PackedBank.compiled e (max g h+3)
  refine ⟨cw,?_⟩
  intro b r k P s B hb width Room h₀ h₁ h2 empty eval maps S
  have hL : 0<1 := Nat.zero_lt_succ _
  have space := Room.old
  have hr := space.pos
  have rk := space.rank
  have bits : 1<b := by
    have lg := (Nat.le_log2 (n:=k+2) (k:=1) (by omega)).mpr (by omega)
    have Z := Room.fit
    have q := Room.rfit
    by_contra! hn
    have t := Nat.pow_le_pow_right (show 0<2 by decide) hn
    simp at t
    omega
  obtain ⟨v₀,E,l,r',_,mem,save⟩ := PackedBank.dimensions_exec g h h₁ h2 bits
  let v := execute laneOne v₀
  have state : v.mem=s.mem := mem
  have kfit : Seed.cols r k≤(k+2)^(max g h+3) := Bank.cols_le hr rk (by have := P.min;omega)
  have leftFit : Bank.ptr g k+13≤(k+2)^(max g h+3) := by
    have kG := Bank.arena (hr.trans_le rk) g
    exact kG.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have rightFit : Bank.ptr h k+13≤(k+2)^(max g h+3) := by
    have kH := Bank.arena (hr.trans_le rk) h
    exact kH.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have low₀ := space.low false
  have low₁ := space.low true
  have limit₀ : Seed.limit r k≤Bank.ptr g k := by change SlotsInit.stop r k≤Bank.ptr g k at low₀;unfold SlotsInit.stop at low₀;omega
  have limit₁ : Seed.limit r k≤Bank.ptr h k := by change SlotsInit.stop r k≤Bank.ptr h k at low₁;unfold SlotsInit.stop at low₁;omega
  obtain ⟨w,A,LW,mw,kw⟩ := run v (B.cache false) false width hr kfit leftFit limit₀ (empty false) hL hb
    (by rw [state];exact h₀) (by rw [state];exact h₁) l rfl (by rw [state];exact S false)
  have leftLow : 1<Bank.ptr g k := by
    have H : 1<Seed.limit r k := by unfold Seed.limit Seed.second Seed.first Slots.base Cold.scratch Cold.right Cold.left;omega
    omega
  have under (p : ℕ) (h : p<Bank.ptr g k) : w.mem (word b p)=s.mem (word b p) := by
    rw [mw _ (.inl (lt_of_le_of_lt (Nat.mod_le _ _) h)),state]
  have Sw : ∀ i j, w.mem (word b (Bank.src true r k+i.val*Seed.cols r k+j.val))=
      Word.enc e b ((B.cache true).base i j) := by
    intro i j
    have hm := Nat.mul_le_mul_right (Seed.cols r k) (Nat.succ_le_of_lt i.isLt)
    have hj := j.isLt
    rw [Nat.succ_mul] at hm
    rw [under _ (by unfold Bank.src Seed.limit at *;simp only [ite_true] at *;omega)]
    exact S true i j
  obtain ⟨t,D,RW,mt,kt⟩ := run w (B.cache true) true width hr kfit rightFit limit₁ (empty true) hL hb
    ((under 0 (by omega)).trans h₀) ((under 1 leftLow).trans h₁)
    ((kw _ (by simp [PackedBank.selectReg])).trans r') ((kw _ (by simp)).trans rfl) Sw
  have gap : PackedBank.ceiling (Bank.ptr g k) q r k 1≤Bank.ptr h k :=
    (Nat.le_add_right _ _).trans Room.nativeGap
  have persist (z : Word b) (hz : z.val<Bank.ptr g k ∨ PackedBank.ceiling (Bank.ptr h k) q r k 1≤z.val) :
      t.mem z=s.mem z := by
    have rise := P.low true k
    have endBelow := Bank.raw_le (Bank.raw h k) q r (Seed.cols r k) 1
    have rightAbove : Bank.ptr h k≤PackedBank.ceiling (Bank.ptr h k) q r k 1 := (Nat.le_add_right _ _).trans endBelow
    change Bank.ptr g k≤Bank.ptr h k at rise
    have right : z.val < Bank.ptr h k ∨ PackedBank.ceiling (Bank.ptr h k) q r k 1 ≤ z.val :=
      hz.elim (fun l => .inl (l.trans_le rise)) Or.inr
    have left : z.val < Bank.ptr g k ∨ PackedBank.ceiling (Bank.ptr g k) q r k 1 ≤ z.val :=
      hz.elim Or.inl (fun r' => .inr (gap.trans (rightAbove.trans r')))
    exact (mt z right).trans ((mw z left).trans (congrFun state z))
  refine ⟨t,.seq (.seq E (block_exec _ _)) (.seq A D),⟨?_,?_,?_,?_,eval⟩,persist,?_,?_,?_⟩
  · rw [persist _ (.inl ((Nat.mod_le _ _).trans_lt (by omega))),h₀]
  · unfold Bank.Header;rw [persist _ (.inl ((Nat.mod_le _ _).trans_lt leftLow)),h₁]
  · intro side
    cases side
    · exact LW.keep (fun z _ hi => mt z (.inl (hi.trans_le gap)))
    · exact RW
  · intro side
    apply Twin.tag_frame (maps side)
    intro z _ hz
    have B := (SlotsInit.bounds side r k).2
    have C := space.low false
    change SlotsInit.stop r k≤Bank.ptr g k at C
    have eq : SlotsInit.inv side r k+Seed.cols r k=SlotsInit.index side r k+2*Seed.cols r k := by
      unfold SlotsInit.inv;omega
    exact persist z (.inl (hz.trans_le (eq.le.trans (B.trans C))))
  · exact (kt 190 (by simp)).trans ((kw 190 (by simp)).trans save.1)
  · exact (kt 191 (by simp)).trans ((kw 191 (by simp)).trans save.2.1)
  · exact (kt 192 (by simp)).trans ((kw 192 (by simp)).trans save.2.2)

end
end WMI.Cost.WideOuter.Reduced

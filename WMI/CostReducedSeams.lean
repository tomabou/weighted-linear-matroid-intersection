import WMI.CostReducedInit
import WMI.CostReducedDigit
import WMI.CostReducedTerminal
import WMI.CostReducedMaterialize

/-! Connect both native seams to the physical very-wide handoff.
The original ordered profile remains protected between first and final
digits; only the last marshal changes the profile register. -/
namespace WMI.Cost.WideOuter.Reduced

open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.Contract WMI.Cold WMI.Cost.Wide
noncomputable section
variable {F : Type} [Field F] {q b r n d P G i : ℕ} {a : Problem F r n} {e : F → Fin q}
variable {s t : State b} {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}

structure Profile (s : State b) (P : ℕ) (lab : Fin keep.card ≃ Kept keep) : Prop where
  load : s.reg 191=word b P
  count : s.mem (word b P)=word b keep.card
  labels : ∀ j : Fin keep.card, s.mem (word b (Gather.selected P j.val))=word b (WideImage.label lab j).val
  fit : P+1+keep.card≤2^b

omit [Field F] in
theorem initial_profile (I : Located.Image s e a d P G lab) : Profile s P lab := by
  have H := I.room.endFit
  have L := I.room.profile
  exact ⟨I.profile,I.data.count,I.data.profile,by omega⟩

omit [Field F] in
theorem Profile.preserve {lo : ℕ} (I : Profile s P lab) (hp : lo≤P)
    (r : t.reg 191=s.reg 191)
    (h : ∀ z : Word b, lo≤z.val → t.mem z=s.mem z) : Profile t P lab := by
  refine ⟨r.trans I.load,?_,?_,I.fit⟩
  · rw [h _ (by rw [word_exact (by have := I.fit;omega)];exact hp)]
    exact I.count
  · intro j
    have hj := j.isLt
    have haddr : Gather.selected P j.val<2^b := by
      have := I.fit
      unfold Gather.selected
      omega
    rw [h _ (by rw [word_exact haddr];unfold Gather.selected;omega)]
    exact I.labels j

def initialCode : Cmd := .seq materialize boot
def initialTicks (r k : ℕ) := materialTicks r k+bootTicks r k

theorem first_from_located (I : Located.Image s e a d P G lab) (ha : a.admissible d)
    (space : scratch r keep.card+keep.card+r≤scratch r n)
    (sep : Slots.base r keep.card+10*r≤P)
    (room : Slots.base r keep.card+10*r<2^b) (hb : 1<b) (hq : q≤2^b)
    (hTop : 2*First.top r n d+1<2^b) (digit : (s.reg 210).val=(First.top r n d).log2) :
    ∃ t, Exec initialCode s (initialTicks r keep.card) t ∧
      FirstImage t e a d lab (firstScale a d keep ha) ∧ Profile t P lab ∧
      t.reg 190=s.reg 190 := by
  obtain ⟨u,Eu,DU,reg,fr⟩ := material_exec I ha.1 space
  have digit' : (u.reg 210).val=(First.top r n d).log2 := by rw [reg 210 (by decide)];exact digit
  obtain ⟨t,E,H,F,keepReg⟩ := execute_first DU ha room hb hq hTop digit'
  have lo : scratch r keep.card+keep.card+r≤Slots.base r keep.card+10*r := by
    unfold Slots.base
    omega
  have finish : Profile t P lab :=
    (initial_profile I).preserve sep (keepReg.2.1.trans (reg 191 (by decide)))
      (fun z hz => (F z (.inr hz)).trans (fr z (lo.trans hz)))
  exact ⟨t,.seq Eu E,H,finish,keepReg.1.trans (reg 190 (by decide))⟩

theorem next_from_resident {m : Current a keep d (i+1)} (H : Resident s e lab m)
    (I : Profile s P lab) (sep : Slots.base r keep.card+10*r≤P) :
    ∃ t, Exec Reset.code s (Reset.clocks r keep.card-1) t ∧
      Fresh s t e lab m ∧ Profile t P lab ∧ t.reg 190=s.reg 190 := by
  obtain ⟨t,E,A,reg⟩ := execute_digit H
  exact ⟨t,E,A,I.preserve sep reg.2.1 (fun z hz => A.raw.frame z (.inr hz)),reg.1⟩

omit [Field F] in
theorem terminal_ready {p : Fin r → Kept keep ⊕ Fin r}
    (I : Profile s P lab) (hr : 0<r) (space : lowProfile r+1+keep.card≤P)
    (room : Slots.base r keep.card+10*r<2^b)
    (h₀ : s.mem (word b 0)=word b r) (h₁ : s.mem (word b 1)=word b keep.card)
    (basis : ∀ j : Fin r, Transfer.pl s r keep.card j.val=number lab (p j)) :
    ∃ t, Exec marshal s (marshalTicks keep.card) t ∧
      LiftOutput.Input t (lowProfile r) (lowBasis r keep.card) (WideImage.label lab) (WideImage.basis lab p) ∧
      LiftOutput.Room b r keep.card (lowProfile r) (lowBasis r keep.card) :=
  marshal_exec ⟨h₀,h₁,I.load,I.count,I.labels,basis⟩ hr space I.fit room

theorem seam_ticks (hr : 0<r) :
    initialTicks r keep.card+marshalTicks keep.card≤420*r*(keep.card+r) := by
  have H : 1≤r*(keep.card+r) := hr.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have HK : keep.card≤r*(keep.card+r) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hr)
  have HR : r≤r*(keep.card+r) := Nat.le_mul_of_pos_right _ (by omega)
  have HKR := Nat.mul_le_mul_left r (Nat.le_add_right keep.card r)
  have A := Nat.mul_le_mul_left 126 H
  have B := Nat.mul_le_mul_left 110 HK
  have C := Nat.mul_le_mul_left 147 HR
  have D := Nat.mul_le_mul_left 14 HKR
  unfold initialTicks materialTicks bootTicks marshalTicks
  nlinarith only [A,B,C,D,show 0≤r*(keep.card+r) from Nat.zero_le _]

theorem seam_ledger {η : ℝ} (hη : 0≤η) {S : WMI.Cost.Scale r (keep.card+r)}
    {p : WMI.Cost.Paths r} (B : WMI.Cost.Buffers S p) :
    ((initialTicks r keep.card+marshalTicks keep.card:ℕ):ℝ) ≤
      420*WMI.Cost.ledger B ((r:ℝ)^η) := by
  have rank:= S.rankPos
  have hr : (1:ℝ)≤r := by exact_mod_cast rank
  have up := Real.one_le_rpow hr hη
  have k : (r:ℝ)*↑(keep.card+r)≤
      (↑(keep.card+r):ℝ)+↑(keep.card+r)*(r:ℝ)*(r:ℝ)^η := by
    have D := mul_le_mul_of_nonneg_left up (by positivity : 0≤(↑(keep.card+r):ℝ)*(r:ℝ))
    nlinarith only [D,Nat.cast_nonneg (α:=ℝ) (keep.card+r)]
  have events : 1≤(B.fullEvents:ℝ) := by
    unfold WMI.Cost.Buffers.fullEvents
    push_cast
    have := Nat.cast_nonneg (α:=ℝ) S.steps
    have := Nat.cast_nonneg (α:=ℝ) B.flushes
    linarith
  have mass : 0≤S.mass := by
    unfold WMI.Cost.Scale.mass WMI.Cost.Epochs.mass
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have ctrl : 0≤WMI.Cost.workEvents S p := by unfold WMI.Cost.workEvents;positivity
  have bill : (r:ℝ)*↑(keep.card+r) ≤ WMI.Cost.ledger B ((r:ℝ)^η) :=
    k.trans ((le_mul_of_one_le_left (by positivity) events).trans
      (le_add_of_nonneg_right (mul_nonneg ctrl (by positivity))))
  have tick : ((initialTicks r keep.card+marshalTicks keep.card:ℕ):ℝ)≤420*(r:ℝ)*↑(keep.card+r) := by
    exact_mod_cast (seam_ticks (keep:=keep) rank)
  exact (by simpa only [mul_assoc] using tick :
    ((initialTicks r keep.card+marshalTicks keep.card:ℕ):ℝ)≤420*((r:ℝ)*↑(keep.card+r))).trans
    (mul_le_mul_of_nonneg_left bill (by norm_num))

end
end WMI.Cost.WideOuter.Reduced


import WMI.PackedDriveBoot
import WMI.PackedBilling
import WMI.PackedWidth

/-!
# Uniform width and clocks for the full row-major rectangular product
A larger shared width is allowed when compiling this subroutine together
with the enclosing solver. Input matrices are unpadded row-major packets.
-/
namespace WMI.Packed.DriveWidth
open WMI.RAM WMI.Contract WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Arena
open WMI.Packed.Evaluation WMI.Packed.Transfer WMI.Packed.DriveBoot
open WMI.TensorSeeds

variable {F : Type} [CommSemiring F] {i j k r q : ℕ}

def degree (a r : ℕ) := (a+1)*Width.exponent r
def degree' (a r g : ℕ) := g+2*degree a r
def extra (r q : ℕ) := (1+q+7+2*r)*q+20
def clock (c : Codec F) (i j k : ℕ) := 936+12*(i+j+k)+5*(13+Tape.cost c)

theorem pow_bound {a u N : ℕ} (_ha : 2 ≤ a) (hu : u ≤ N+2) :
    a*u ≤ (N+2)^(a+1) := by
  have hk : a ≤ (N+2)^a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  simpa only [Nat.pow_succ] using Nat.mul_le_mul hk hu

theorem work_bound {a u h N : ℕ} (ha : 2 ≤ a) (hu : u ≤ N+2)
    (d : DepthFits a u h) (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r) :
    work i j k r h ≤ (N+2)^(degree a r) := by
  have hx : 2^h ≤ (N+2)^(a+1) :=
    (Nat.pow_le_pow_left ha h).trans (d.2.1.le.trans (pow_bound ha hu))
  have ha' : Width.exponent r ≤ 2^(Width.exponent r) := Nat.lt_two_pow_self.le
  apply (Width.work_pow hi hj hk h).trans ((Nat.pow_le_pow_left ha' h).trans _)
  rw [← Nat.pow_mul,Nat.mul_comm (Width.exponent r) h,Nat.pow_mul,degree,Nat.pow_mul]
  exact Nat.pow_le_pow_left hx _

theorem space_bound {a u h N g bank : ℕ} (ha : 2 ≤ a) (hu : u ≤ N+2)
    (d : DepthFits a u h) (hBank : bank ≤ (N+2)^g)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r) :
    cursor bank q r h+4*records i j k r h ≤ (N+2)^(extra r q+degree' a r g) := by
  let W := work i j k r h
  let x := N+2
  let D := degree' a r g
  let K := extra r q
  have hW : W ≤ x^(degree a r) := work_bound ha hu d hi hj hk
  have hW₂ : W*W ≤ x^D := (Nat.mul_le_mul hW hW).trans (by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by unfold D degree'; omega))
  have hW' : W ≤ x^D := hW.trans (Nat.pow_le_pow_right (by omega) (by unfold D degree'; omega))
  have hb : bank ≤ x^D := hBank.trans (Nat.pow_le_pow_right (by omega) (by unfold D degree'; omega))
  have hq : q ≤ q*x^D := by
    simpa using Nat.mul_le_mul_left q (Nat.one_le_pow D x (by omega))
  have hdim : r^h ≤ W := Schedule.pow_le_work i j k r h
  have hW1 : 1 ≤ W := (Nat.one_le_pow _ _ (by omega)).trans hdim
  have hm : physical bank q r h ≤ bank+q+(7+2*r)*(W*W) := by
    have H := Arena.space_bound bank q i j k r h h₄
    have H' : r^h ≤ W*W := hdim.trans (by
      simpa using Nat.mul_le_mul_right W hW1)
    unfold physical
    apply (Nat.add_le_add H H').trans
    exact le_of_eq (by unfold W; ring)
  have hc : physical bank q r h ≤ (1+q+7+2*r)*x^D := by
    apply hm.trans
    apply (Nat.add_le_add (Nat.add_le_add hb hq) (Nat.mul_le_mul_left (7+2*r) hW₂)).trans
    exact le_of_eq (by ring)
  have hr := (records_le hi hj hk h₁ h₂ h₃ h₄ h).trans (Nat.mul_le_mul_left 5 hW')
  have hs : cursor bank q r h+4*records i j k r h ≤ K*x^D := by
    apply (Nat.add_le_add (Nat.mul_le_mul_right q hc) (Nat.mul_le_mul_left 4 hr)).trans
    exact le_of_eq (by unfold K extra; ring)
  have hK : K ≤ x^K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  exact hs.trans (by
    apply (Nat.mul_le_mul_right (x^D) hK).trans
    rw [← Nat.pow_add])

theorem legal_up {b₀ b : ℕ} {P : Program} (h : b₀ ≤ b) (L : legalCode b₀ P) :
    legalCode b P := by
  have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  refine ⟨L.1.trans_le hp,fun o ho => ?_⟩
  have hh := L.2 o ho
  unfold legalInstruction at hh ⊢
  cases o with
  | scalar x => cases x <;> first | exact LT.lt.trans_le hh hp | trivial
  | jz => exact LT.lt.trans_le hh hp
  | jump => exact LT.lt.trans_le hh hp
  | halt => trivial

/-- One finite program and fixed logarithmic word multiplier. It accepts both
rectangular skinny/wide shape contracts by letting the client supply the
mathematical consequence of the chosen radix, not a padding witness or tape.
Extents and both raw operand pointers are ordinary input registers. -/
theorem row_major (enc : F ≃ Fin q) (R : Recipe F i j k r) (a g : ℕ) (ha : 2 ≤ a)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r) :
    let c := Image.codec enc
    let P := compile (DriveBoot.program a c R enc)
    let C := RankOne.factor q (a+1+extra r q+degree' a r g) P
    0 < C ∧ ∀ N b u bank z0 X Y p l w : ℕ, wordBits C N ≤ b →
      0 < u → u ≤ N+2 → bank ≤ (N+2)^g → z0 < bank+q →
      X+p*l ≤ bank → Y+l*w ≤ bank →
      (∀ h, DepthFits a u h → p ≤ i^h ∧ l ≤ k^h ∧ w ≤ j^h) →
      legalCode b P ∧ ∀ s : State b, Input s bank z0 u X Y p l w →
      ∃ h t n, DepthFits a u h ∧ RAM.run P n (word b 0) s = some t ∧
        n ≤ clock c i j k*(work i j k r h+(h+1)^2*r^h) ∧
        ∀ (lane : Fin b) (v : Values F (physical bank q r h))
          (M : Matrix (Fin p) (Fin l) F) (N : Matrix (Fin l) (Fin w) F),
          Represents c s lane v → Constants v enc bank z0 → flat v X M → flat v Y N →
          ∀ (row : Fin p) (col : Fin w) (wire : Fin (physical bank q r h)),
            wire.val = Arena.wires bank q r h+(row.val*j^h+col.val) →
            Enc c t (base c b wire) lane ((M*N) row col) := by
  intro c P C
  have hC : 4 ≤ C := by unfold C RankOne.factor; omega
  refine ⟨by omega,?_⟩
  intro N b u bank z0 X Y p l w hb hu hu' hBank hz hx hy shape
  let D := a+1+extra r q+degree' a r g
  obtain ⟨hL,_,hbig⟩ := RankOne.enough q D N P
  have hlegal := legal_up hb hL
  have fit : (N+2)^(D+3+1) < 2^b := hbig.trans_le (Nat.pow_le_pow_right (by decide) hb)
  have hbb : 2 < b := by
    have hb' : C ≤ wordBits C N := by unfold wordBits; rw [Nat.mul_add,Nat.mul_one]; omega
    omega
  have room : ∀ h, DepthFits a u h →
      Room (physical bank q r h) bank q (first bank q) (second bank q r h) (output bank q r h)
        (temp bank q r h) z0 r h i j k p l w X Y (Arena.wires bank q r h) := by
    intro h hh
    obtain ⟨hp,hl,hw⟩ := shape h hh
    exact Room.plan hx hy hz (Nat.le_refl _) hi hj hk hp hl hw
  have safe : ∀ h, DepthFits a u h → cursor bank q r h+4*records i j k r h < 2^b ∧ r^h < 2^b := by
    intro h hh
    refine ⟨(space_bound (q:=q) ha hu' hh hBank hi hj hk h₁ h₂ h₃ h₄).trans_lt ?_,?_⟩
    · exact (Nat.pow_le_pow_right (by omega) (by unfold D; omega)).trans_lt fit
    · have hw := work_bound ha hu' hh hi hj hk
      exact (Schedule.pow_le_work i j k r h).trans_lt (hw.trans_lt
        ((Nat.pow_le_pow_right (by omega) (by unfold D degree'; omega)).trans_lt fit))
  have hFit : a*u ≤ 2^b :=
    (pow_bound ha hu').trans ((Nat.pow_le_pow_right (by omega) (by unfold D; omega)).trans fit.le)
  refine ⟨hlegal,fun s H => ?_⟩
  obtain ⟨h,t,n,hDepth,he,hc,hOut⟩ := DriveBoot.exec c R enc (Image.codec_len enc) hi hj hk h₁ h₂ h₃ h₄
    ha hu H hFit hbb room safe (by intro m hm; exact Image.layout enc (by simpa [c] using hm))
  have hspan := hlegal.1
  change (compile (DriveBoot.program a c R enc)).length < 2^b at hspan
  rw [compile_length] at hspan
  refine ⟨h,t,n+1,hDepth,he.run_compile (by omega),?_,hOut⟩
  have hcost := charge_le c hi hj hk h₁ h₂ h₃ h₄ h
  have h0 := (Nat.lt_two_pow_self (n:=h)).trans_le ((Nat.pow_le_pow_left h₄ h).trans
    (Schedule.pow_le_work i j k r h))
  unfold clock
  rw [show 936+12*(i+j+k)+5*(13+Tape.cost c) =
    (900+12*(i+j+k)+5*(13+Tape.cost c))+36 by omega,Nat.add_mul]
  omega

/-- Skinny square-root inner dimension follows from the same padded
outer depth without a powered lookup. -/
theorem thin_shape {a u h p l w : ℕ} (hu : 0 < u) (hh : DepthFits (a^2) u h)
    (hp : p ≤ u) (hl : l ≤ Nat.sqrt (u-1)+1) (hw : w ≤ u) :
    p ≤ (a^2)^h ∧ l ≤ a^h ∧ w ≤ (a^2)^h := by
  refine ⟨hp.trans hh.1,hl.trans ?_,hw.trans hh.1⟩
  apply Nat.succ_le_of_lt
  apply Nat.sqrt_lt'.mpr
  rw [← Nat.pow_mul,Nat.mul_comm h 2,Nat.pow_mul]
  have hu' := hh.1
  omega

theorem wide_shape {a C u h p l w : ℕ} (hh : DepthFits a u h)
    (hp : p ≤ u) (hl : l ≤ u) (hw : w ≤ u^C) :
    p ≤ a^h ∧ l ≤ a^h ∧ w ≤ (a^C)^h := by
  refine ⟨hp.trans hh.1,hl.trans hh.1,hw.trans ?_⟩
  rw [← Nat.pow_mul,Nat.mul_comm C h,Nat.pow_mul]
  exact Nat.pow_le_pow_left hh.1 _

end WMI.Packed.DriveWidth


import WMI.PackedBoot
import WMI.PackedImage
import WMI.RankOne

/-! # One legal finite program with uniformly logarithmic word length -/
namespace WMI.Packed.Width
open WMI.RAM WMI.Contract WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Arena WMI.Packed.Evaluation
open WMI.TensorSeeds

variable {F : Type} [CommSemiring F] {i j k r q : ℕ}

def exponent (r : ℕ) := r+6*r^2

theorem work_pow (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r) (h : ℕ) :
    work i j k r h ≤ (exponent r)^h := by
  induction h with
  | zero => simp [work]
  | succ h ih =>
    have hr : r ≤ exponent r := by unfold exponent; omega
    have hp := Nat.pow_le_pow_left hr h
    have hh := Nat.add_le_add (Nat.mul_le_mul_left r ih) (Nat.mul_le_mul_left (6*r^2) hp)
    apply (work_step (i:=i) (j:=j) (k:=k) (r:=r) (by simp [hi,hj,hk,Nat.mul_comm j k]) h).trans
    exact hh.trans (le_of_eq (by rw [Nat.pow_succ,exponent]; ring))

private theorem compact_work (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    {h N : ℕ} (hn : 2^h ≤ N+2) :
    work i j k r h ≤ (N+2)^(exponent r) := by
  have hk' : exponent r ≤ 2^(exponent r) := Nat.lt_two_pow_self.le
  apply (work_pow hi hj hk h).trans ((Nat.pow_le_pow_left hk' h).trans _)
  rw [← Nat.pow_mul,Nat.mul_comm (exponent r) h,Nat.pow_mul]
  exact Nat.pow_le_pow_left hn _

def scale (r q a : ℕ) : ℕ :=
  (1+q+6+2*r)*q +8 + a + 2*exponent r

private theorem space (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    {h N a bank : ℕ} (hn : 2^h ≤ N+2) (hBank : bank ≤ (N+2)^a) :
    Arena.wires bank q r h*q + 4*Producer.budget i j k r h ≤ (N+2)^(scale r q a) := by
  let X := N+2
  let D := a+2*exponent r
  let K := (1+q+6+2*r)*q+8
  let W := work i j k r h
  have hw : W ≤ X^(exponent r) := compact_work hi hj hk hn
  have hw₂ : W*W ≤ X^D := by
    exact (Nat.mul_le_mul hw hw).trans (by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by unfold D; omega))
  have hb : bank ≤ X^D := hBank.trans (Nat.pow_le_pow_right (by omega) (by unfold D; omega))
  have hX : 1 ≤ X^D := Nat.one_le_pow _ _ (by omega)
  have hq : q ≤ q*X^D := by simpa using Nat.mul_le_mul_left q hX
  have hwb : Arena.wires bank q r h ≤ (1+q+6+2*r)*X^D := by
    have hclaim := Arena.space_bound bank q i j k r h h₄
    change Arena.wires bank q r h ≤ bank+q+(6+2*r)*W*W at hclaim
    rw [Nat.mul_assoc] at hclaim
    apply hclaim.trans
    have h' := Nat.mul_le_mul_left (6+2*r) hw₂
    exact (Nat.add_le_add (Nat.add_le_add hb hq) h').trans (le_of_eq (by ring))
  have hb' : Producer.budget i j k r h ≤ 2*W := by
    simpa [Producer.budget] using Schedule.record_bound h₁ h₂ h₃ (by omega : 0 < r) 0 h
  have hw' : W ≤ X^D := hw.trans (Nat.pow_le_pow_right (by omega) (by unfold D; omega))
  have hclaim : Arena.wires bank q r h*q + 4*Producer.budget i j k r h ≤ K*X^D := by
    apply (Nat.add_le_add (Nat.mul_le_mul_right q hwb) (Nat.mul_le_mul_left 4 (hb'.trans
      (Nat.mul_le_mul_left 2 hw')))).trans
    exact le_of_eq (by unfold K; ring)
  have hK : K ≤ X^K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  exact hclaim.trans (by
    apply (Nat.mul_le_mul_right (X^D) hK).trans
    rw [← Nat.pow_add]
    exact le_of_eq (by unfold X K D scale; congr 1; omega))

theorem prepared_logarithmic (enc : F ≃ Fin q) (R : Recipe F i j k r) (a : ℕ)
    (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r) :
    let p := compile (Boot.program (Image.codec enc) enc R)
    let C := RankOne.factor q (scale r q a) p
    0 < C ∧ ∀ h N bank z0 : ℕ, 2^h ≤ N+2 → bank ≤ (N+2)^a → z0 < bank+q →
      let b := wordBits C N
      let m := Arena.wires bank q r h
      legalCode b p ∧ ∀ s : State b, s.reg 50 = word b bank → s.reg 56 = word b z0 →
      s.reg 61 = word b h → s.reg 20 = word b (m*q) →
      ∃ t steps, RAM.run p steps (word b 0) s = some t ∧
        steps ≤ 26+4*h+(743+2*(13+cost (Image.codec enc)))*work i j k r h ∧
        ∀ (lane : Fin b) (v : Values F m) (x y : ℕ → F)
          (M : Recipe.Mat F i k h) (N : Recipe.Mat F k j h),
          Represents (Image.codec enc) s lane v → Constants v enc bank z0 →
          Apply.Slab v (first bank q) 1 ((i*k)^h) (fun _ => x) →
          Apply.Slab v (second bank q r h) 1 ((k*j)^h) (fun _ => y) →
          Digits.Holds M x → Digits.Holds N y →
          ∀ (u : Fin (i^h)) (w : Fin (j^h)) (wire : Fin m),
            wire.val = output bank q r h+(Digits.addr i j h (u,w)).val →
            Enc (Image.codec enc) t (base (Image.codec enc) b wire) lane ((M*N) u w) := by
  intro p C
  have hc : 4 ≤ C := by unfold C RankOne.factor; omega
  refine ⟨by omega,?_⟩
  intro h N bank z0 hw hBank hZ b m
  obtain ⟨hlegal,_,hfit⟩ := RankOne.enough q (scale r q a) N p
  have hbig : (N+2)^(scale r q a) < 2^b := (Nat.pow_le_pow_right (by omega) (by omega)).trans_lt hfit
  have hspace : m*q+4*Producer.budget i j k r h < 2^b :=
    (space (q:=q) h₁ h₂ h₃ h₄ hi hj hk hw hBank).trans_lt hbig
  have hbb : 2 < b := by
    unfold b wordBits
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hh : h < 2^b := (Nat.lt_two_pow_self.trans_le hw).trans_le
    ((show N+2 ≤ (N+2)^(scale r q a+3+1) by
      simpa using (Nat.pow_le_pow_right (show 1 ≤ N+2 by omega) (show 1≤scale r q a+3+1 by omega))).trans hfit.le)
  have hR : r^h < 2^b := by
    apply (Schedule.pow_le_work i j k r h).trans_lt
    exact (compact_work hi hj hk hw).trans_lt
      (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by unfold scale; omega)) hbig)
  refine ⟨hlegal,fun s hs hz hd hp => ?_⟩
  obtain ⟨t,steps,he,hclock,hout⟩ := Boot.boot_exec (Image.codec enc) enc (Image.codec_len enc)
    R hi hj hk h₁ h₂ h₃ h₄ (Nat.le_refl m) hZ (Image.layout enc (by omega)) (by simp)
    hs hz hd hp hbb hh hR hspace
  have hspan := hlegal.1
  change (compile (Boot.program (Image.codec enc) enc R)).length < 2^b at hspan
  rw [compile_length] at hspan
  exact ⟨t,steps+1,he.run_compile (by omega),by omega,hout⟩

end WMI.Packed.Width


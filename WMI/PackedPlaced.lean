import WMI.PackedAccelerated
import WMI.PackedRelocate

/-!
# Relocatable, time-bounded packed matrix subroutines

In addition to a standalone counted run, these theorems provide a
structured execution suitable for composition. All numerical pointers
in the packed ABI are relative to r255, except r255 itself. The offset
is measured in words; every operand base is measured in wires of q words.
The returned memory outside the used half-open interval is unchanged.
-/
namespace WMI.Packed.Relocate
open WMI.RAM WMI.Contract WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Arena
open WMI.Packed.Evaluation WMI.Packed.Transfer WMI.Packed.DriveBoot
open WMI.TensorSeeds
variable {F : Type} [Field F] {i j k r a q g : ℕ} {s : ℝ}

private theorem saved_rebase (c : Cmd) (ok : Safe c) (z : Reg) (hz : 136 < z.val)
    (hz' : z ≠ 254) : Rows.saves z (rebase c) = true := by
  have hn (x : Reg) (h : x.val ≤ 136) : z ≠ x := by intro e; subst x; omega
  induction c with
  | skip => rfl
  | op o =>
    cases o with
    | lit d v => simp [rebase,scalar,Rows.saves,Rows.silent,hn d ok]
    | mov d x =>
      have h : d.val ≤ 136 ∧ x.val ≤ 136 := ok
      simp [rebase,scalar,Rows.saves,Rows.silent,hn d h.1]
    | load d x =>
      have h : d.val ≤ 136 ∧ x.val ≤ 136 := ok
      simp [rebase,scalar,Rows.saves,Rows.silent,hn d h.1,hz']
    | store x v => simp [rebase,scalar,Rows.saves,Rows.silent,hz']
    | alu f d x y =>
      have h : d.val ≤ 136 ∧ x.val ≤ 136 ∧ y.val ≤ 136 := ok
      simp [rebase,scalar,Rows.saves,Rows.silent,hn d h.1]
  | seq x y h₁ h₂ =>
    rw [Safe] at ok
    exact (Bool.and_eq_true _ _).mpr ⟨h₁ ok.1,h₂ ok.2⟩
  | branch r x y h₁ h₂ =>
    rw [Safe] at ok
    exact (Bool.and_eq_true _ _).mpr ⟨h₁ ok.2.1,h₂ ok.2.2⟩
  | loop r x ih =>
    rw [Safe] at ok
    exact ih ok.2

def Family (enc : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (s : ℝ) : Prop :=
  ∃ (cmd : Cmd) (Cword radix rows cols inner rank : ℕ) (Ctime : ℝ),
    0 < Cword ∧ 2 ≤ radix ∧ 0 < Ctime ∧ 0 < rows ∧ 0 < cols ∧ 0 < inner ∧ 2 ≤ rank ∧
    rows*cols ≤ rank ∧ rows*inner ≤ rank ∧ inner*cols ≤ rank ∧
    (∀ z : Reg, 136 < z.val → z ≠ 254 → Rows.saves z cmd = true) ∧
    ∀ N b u bank z X Y p l w : ℕ, wordBits Cword N ≤ b →
      0 < u → u ≤ N+2 → bank ≤ (N+2)^g → z < bank+q →
      X+p*l ≤ bank → Y+l*w ≤ bank → shape u p l w →
      legalCode b (compile cmd) ∧ ∀ (s₀ : State b) (off : Word b), Input s₀ bank z u X Y p l w →
        s₀.reg 255 = off → off.val ≤ (N+2)^g →
        ∃ h t n, DepthFits radix u h ∧ p ≤ rows^h ∧ l ≤ inner^h ∧ w ≤ cols^h ∧
          Exec cmd s₀ n t ∧ RAM.run (compile cmd) (n+1) (word b 0) s₀ = some t ∧
          ((n+1:ℕ):ℝ) ≤ Ctime*(u:ℝ)^s ∧ Preserves s₀ t ∧
          off.val+Guard.limit bank q rows cols inner rank h < 2^b ∧
          (∀ x : Word b, x.val < off.val ∨ off.val+Guard.limit bank q rows cols inner rank h ≤ x.val →
            t.mem x = s₀.mem x) ∧
          ∀ (lane : Fin b) (v : Values F (physical bank q rank h))
            (M : Matrix (Fin p) (Fin l) F) (N : Matrix (Fin l) (Fin w) F),
            Represents (Image.codec enc) (virtual off s₀) lane v → Constants v enc bank z →
            Transfer.flat v X M → Transfer.flat v Y N →
            ∀ (x : Fin p) (y : Fin w) (wire : Fin (physical bank q rank h)),
              wire.val = Arena.wires bank q rank h+(x.val*cols^h+y.val) →
              Enc (Image.codec enc) (virtual off t) (base (Image.codec enc) b wire) lane ((M*N) x y)

omit [Field F] in
private theorem time_bound (c : Codec F) (hi : i*k ≤ r) (hj : k*j ≤ r) (hk : i*j ≤ r)
    (h₁ : 0 < i) (h₂ : 0 < j) (h₃ : 0 < k) (h₄ : 2 ≤ r)
    (h : ℕ) :
    2*(26+9*h+Transfer.charge c i j k r h)+1 ≤
      (2*DriveWidth.clock c i j k)*(work i j k r h+(h+1)^2*r^h) := by
  have hc := charge_le c hi hj hk h₁ h₂ h₃ h₄ h
  have h0 := (Nat.lt_two_pow_self (n:=h)).trans_le ((Nat.pow_le_pow_left h₄ h).trans
    (Schedule.pow_le_work i j k r h))
  unfold DriveWidth.clock
  rw [show 936+12*(i+j+k)+5*(13+Tape.cost c) =
    (900+12*(i+j+k)+5*(13+Tape.cost c))+36 by omega,
    Nat.mul_assoc 2 (900+12*(i+j+k)+5*(13+Tape.cost c)+36),
    Nat.add_mul (900+12*(i+j+k)+5*(13+Tape.cost c)) 36]
  omega

theorem family (enc : F ≃ Fin q) {shape : ℕ → ℕ → ℕ → ℕ → Prop}
    (K : ReindexCost.ReindexedKernel F i j k r a s)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hr : 2 ≤ r) (ha : 2 ≤ a)
    (geometry : ∀ u p l w, 0 < u → shape u p l w → ∀ h, DepthFits a u h →
      p ≤ i^h ∧ l ≤ k^h ∧ w ≤ j^h) :
    Family enc g shape s := by
  obtain ⟨Kernel,hD⟩ := K
  obtain ⟨C,hC,ht⟩ := hD
  have harea := area Kernel hi hj hk
  have hL : i*k ≤ r := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans harea)
  have hR : k*j ≤ r := by
    rw [Nat.mul_comm]
    exact (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans harea)
  have hO : i*j ≤ r := (Nat.le_max_left _ _).trans harea
  obtain ⟨R,_⟩ := Kernel
  let c := Image.codec enc
  let cmd := rebase (DriveBoot.program a c R enc)
  let D := a+1+DriveWidth.extra r q+DriveWidth.degree' a r g
  let Cword := RankOne.factor q D (compile cmd)
  let E := 2*DriveWidth.clock c i j k
  have hE : 0 < (E:ℝ) := by unfold E DriveWidth.clock; positivity
  have hCW : 4 ≤ Cword := by unfold Cword RankOne.factor; omega
  refine ⟨cmd,Cword,a,i,j,k,r,(E:ℝ)*C,by omega,ha,by positivity,hi,hj,hk,hr,hO,hL,hR,saved_rebase _ (kernel_safe a c R enc),?_⟩
  intro N b u bank z X Y p l w hb hu hu' hBank hz hx hy hshape
  obtain ⟨hLegal,_,hbig⟩ := RankOne.enough q D N (compile cmd)
  have legal := DriveWidth.legal_up hb hLegal
  have fit : (N+2)^(D+3+1) < 2^b := hbig.trans_le (Nat.pow_le_pow_right (by decide) hb)
  have hbb : 2 < b := by
    have hb' : Cword ≤ wordBits Cword N := by unfold wordBits; rw [Nat.mul_add,Nat.mul_one]; omega
    omega
  have hFit : a*u ≤ 2^b :=
    (DriveWidth.pow_bound ha hu').trans ((Nat.pow_le_pow_right (by omega) (by unfold D; omega)).trans fit.le)
  refine ⟨legal,fun s₀ off H ho hOff => ?_⟩
  have safe (h : ℕ) (hh : DepthFits a u h) :
      off.val+Guard.limit bank q i j k r h < 2^b ∧ r^h < 2^b := by
    have hlim := DriveWidth.space_bound (q:=q) ha hu' hh hBank hL hR hO hi hj hk hr
    have hb₀ : off.val ≤ (N+2)^D := hOff.trans <|
      Nat.pow_le_pow_right (by omega) (by unfold D DriveWidth.degree'; omega)
    have hb₁ : Guard.limit bank q i j k r h ≤ (N+2)^D :=
      hlim.trans (Nat.pow_le_pow_right (by omega) (by unfold D; omega))
    have hb₂ : (N+2)^D+(N+2)^D ≤ (N+2)^(D+1) := by
      rw [Nat.pow_succ,← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by omega)
    exact ⟨((Nat.add_le_add hb₀ hb₁).trans hb₂).trans_lt
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans_lt fit),
      (Schedule.pow_le_work i j k r h).trans_lt ((DriveWidth.work_bound ha hu' hh hL hR hO).trans_lt
        ((Nat.pow_le_pow_right (by omega) (by unfold D DriveWidth.degree'; omega)).trans_lt fit))⟩
  obtain ⟨h,t,n,hD,he,hsteps,hreg,hm,hout⟩ := multiply c R enc off (Image.codec_len enc)
    hL hR hO hi hj hk hr ha hu H hFit hbb ho hx hy hz (geometry _ _ _ _ hu hshape) safe
    (by intro m hm; exact Image.layout enc (by simpa [c] using hm))
  obtain ⟨h',hp,hp',hbnd⟩ := ht u hu
  have hd := Accelerated.same_depth ha hD hp hp'
  subst h'
  have heq : (((h+1)^2*r^h : ℕ):ℝ)=((h:ℝ)+1)^2*(r:ℝ)^h := by push_cast; rfl
  have hn : (((n+1):ℕ):ℝ) ≤ (E:ℝ)*((work i j k r h:ℝ)+((h:ℝ)+1)^2*(r:ℝ)^h) := by
    rw [← heq,← Nat.cast_add,← Nat.cast_mul]
    exact_mod_cast (Nat.add_le_add_right hsteps 1).trans (time_bound c hL hR hO hi hj hk hr h)
  obtain ⟨hp0,hl0,hw0⟩ := geometry u p l w hu hshape h hD
  have hspan := legal.1
  rw [compile_length] at hspan
  exact ⟨h,t,n,hD,hp0,hl0,hw0,he,he.run_compile (by change cmd.span < 2^b; omega),hn.trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbnd hE.le),hreg,(safe h hD).1,hm,hout⟩

theorem accelerated (enc : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0 < η) :
    Family enc g (fun u p l w => p≤u ∧ l≤Nat.sqrt (u-1)+1 ∧ w≤u) (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1/(4*(C:ℝ)) < η/4 ∧
      Family enc g (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) (1+(C:ℝ)+η/2) := by
  obtain ⟨C,hC,hηC,h⟩ := ReindexCost.accelerated F hη
  obtain ⟨⟨m,r,_,hm,hr,hK⟩,⟨v,z,_,hv,hz,hK'⟩⟩ := h 0
  refine ⟨family enc hK (by positivity) (by positivity) (by omega) hr ?_
    (fun _ _ _ _ hu hshape _ hh => DriveWidth.thin_shape hu hh hshape.1 hshape.2.1 hshape.2.2),
    C,hC,hηC,family enc hK' (by omega) (by positivity) (by omega) hz hv
      (fun _ _ _ _ _ hshape _ hh => DriveWidth.wide_shape hh hshape.1 hshape.2.1 hshape.2.2)⟩
  exact (show 2 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left hm _)

end WMI.Packed.Relocate


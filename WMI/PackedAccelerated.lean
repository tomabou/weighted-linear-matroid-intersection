import WMI.PackedDriveWidth
import WMI.PackedReindexCost

/-!
# Time-bounded uniform thin and very-wide row-major matrix kernels
Both include the runtime padding discovery, data transfers, recursive
producer, gate consumer and halt. The output uses the known padded stride
in a disjoint bank. Operand symbol planes are part of the input interface.
-/
namespace WMI.Packed.Accelerated
open WMI.RAM WMI.Contract WMI.Packed.Tape WMI.Packed.Tensor WMI.Packed.Arena
open WMI.Packed.Evaluation WMI.Packed.Transfer WMI.Packed.DriveBoot
open WMI.TensorSeeds
variable {F : Type} [Field F] {i j k r a q g : ℕ} {s : ℝ}

/-- Finite, executable kernel. The numerical parameter g bounds the input
wire bank by a fixed power of the external size. A solver may use a single
width larger than each of its separately certified kernel minima. -/
def Family (enc : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (s : ℝ) : Prop :=
  ∃ (P : Program) (Cword radix rows cols rank : ℕ) (Ctime : ℝ),
    0 < Cword ∧ 2 ≤ radix ∧ 0 < Ctime ∧
    ∀ N b u bank z0 X Y p l w : ℕ, wordBits Cword N ≤ b →
      0 < u → u ≤ N+2 → bank ≤ (N+2)^g → z0 < bank+q →
      X+p*l ≤ bank → Y+l*w ≤ bank → shape u p l w →
      legalCode b P ∧ ∀ initial : State b, Input initial bank z0 u X Y p l w →
        ∃ h t n, DepthFits radix u h ∧ p ≤ rows^h ∧ w ≤ cols^h ∧ RAM.run P n (word b 0) initial = some t ∧
          (n:ℝ) ≤ Ctime*(u:ℝ)^s ∧
          ∀ (lane : Fin b) (v : Values F (physical bank q rank h))
            (M : Matrix (Fin p) (Fin l) F) (N : Matrix (Fin l) (Fin w) F),
            Represents (Image.codec enc) initial lane v → Constants v enc bank z0 →
            flat v X M → flat v Y N →
            ∀ (x : Fin p) (y : Fin w) (wire : Fin (physical bank q rank h)),
              wire.val = Arena.wires bank q rank h+(x.val*cols^h+y.val) →
              Enc (Image.codec enc) t (base (Image.codec enc) b wire) lane ((M*N) x y)

theorem same_depth {a u h j : ℕ} (ha : 2 ≤ a) (hh : DepthFits a u h)
    (h₁ : u ≤ a^j) (h₂ : a^j < a*u) : h=j := by
  apply le_antisymm
  · by_contra! hc
    have hh' := hh.2.2 j hc
    omega
  · by_contra! hc
    have hp := Nat.pow_le_pow_right (show 0 < a by omega) (show h+1 ≤ j by omega)
    rw [Nat.pow_succ'] at hp
    have hb := Nat.mul_le_mul_left a hh.1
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
  let P := compile (DriveBoot.program a c R enc)
  let Cword := RankOne.factor q (a+1+DriveWidth.extra r q+DriveWidth.degree' a r g) P
  let K := DriveWidth.clock c i j k
  have hK : 0 < (K:ℝ) := by unfold K DriveWidth.clock; positivity
  obtain ⟨hWord,hcode⟩ := DriveWidth.row_major enc R a g ha hL hR hO hi hj hk hr
  refine ⟨P,Cword,a,i,j,r,(K:ℝ)*C,hWord,ha,by positivity,?_⟩
  intro N b u bank z0 X Y p l w hb hu hN hBank hz hX hY hshape
  obtain ⟨hLegal,hExec⟩ := hcode N b u bank z0 X Y p l w hb hu hN hBank hz hX hY
    (geometry _ _ _ _ hu hshape)
  refine ⟨hLegal,fun initial H => ?_⟩
  obtain ⟨h,t,n,hD,he,hsteps,hout⟩ := hExec initial H
  obtain ⟨h',hp,hp',hbnd⟩ := ht u hu
  have hd := same_depth ha hD hp hp'
  subst h'
  have heq : (((h+1)^2*r^h : ℕ):ℝ)=((h:ℝ)+1)^2*(r:ℝ)^h := by push_cast; rfl
  have hn : (n:ℝ) ≤ (K:ℝ)*((work i j k r h:ℝ)+((h:ℝ)+1)^2*(r:ℝ)^h) := by
    rw [← heq,← Nat.cast_add,← Nat.cast_mul]
    exact_mod_cast hsteps
  obtain ⟨hp0,_,hw0⟩ := geometry u p l w hu hshape h hD
  exact ⟨h,t,n,hD,hp0,hw0,he,hn.trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbnd hK.le),hout⟩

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

end WMI.Packed.Accelerated


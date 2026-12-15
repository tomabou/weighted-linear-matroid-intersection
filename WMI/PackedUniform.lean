import WMI.PackedPacket
import WMI.RankOne

/-!
# A uniform word bound for scalar-input, tape-supplied accelerated packets

The same finite program and the same logarithmic word-size multiplier
work for all dimensions in a family. The tape is independent of the scalar
data; the results occupy the last p*w wires in row-major order. The run includes reading the
header, broadcasting every literal and left cell, packing every right
cell, executing all supplied gates, and halting. It explicitly does
**not** generate the gate tape.
-/
namespace WMI.Packed.Packet

open WMI.RAM WMI.Contract WMI.Packed.MatrixTape WMI.Packed.Tape WMI.Packed.RowMajor
variable {F : Type} [Field F] {q p k w L N u t : ℕ}

private theorem reserve (e : F ≃ Fin q) {s D : ℝ} (hD : 0 < D) :
    ∃ c : ℕ, 0 < c ∧ ∀ u t p k w L N : ℕ,
      0 < u → (t:ℝ) ≤ D*(u:ℝ)^s → u ≤ N → p ≤ N → k ≤ N → w*L ≤ N →
      0 < L → L ≤ logUnit N →
      let b := wordBits c N
      legalCode b (compile (kernel e)) ∧ L ≤ b ∧
        cap p k w L q t * q + 4*t < 2^b := by
  let d := ⌈s⌉₊ + 2
  let M := ⌈D⌉₊
  let K := (10+q+M)*q + 4*M
  let P := compile (kernel e)
  let c := RankOne.factor q (K+d) P
  have hc : 0 < c := by unfold c RankOne.factor; omega
  refine ⟨c,hc,?_⟩
  intro u t p k w L N hu ht huN hp hk hw hl hL b
  let R := (N+2)^d
  have hr : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  have ht' : t ≤ M*R := by
    have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
    have hg : (t:ℝ) ≤ (M:ℝ) * (u:ℝ)^d := by
      apply ht.trans
      rw [← Real.rpow_natCast]
      exact mul_le_mul (Nat.le_ceil D)
        (Real.rpow_le_rpow_of_exponent_le hu1 ((Nat.le_ceil s).trans
          (Nat.cast_le.mpr (Nat.le_add_right _ _)))) (by positivity) (by positivity)
    have hv : t ≤ M*u^d := by exact_mod_cast hg
    exact hv.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hsq : N*N ≤ R := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_left (show N ≤ N+2 by omega) 2).trans
      (Nat.pow_le_pow_right (by omega) (by unfold d; omega))
  have hw' : w ≤ N := (show w ≤ w*L by simpa using Nat.mul_le_mul_left w hl).trans hw
  have hpk := (Nat.mul_le_mul hp hk).trans hsq
  have hkw := (Nat.mul_le_mul hk hw').trans hsq
  have hfull := (Nat.mul_le_mul hk hw).trans hsq
  have hcap : cap p k w L q t ≤ (10+q+M)*R := by
    have hq : q ≤ q*R := by simpa using Nat.mul_le_mul_left q hr
    rw [Nat.add_mul, Nat.add_mul]
    unfold cap wires prefixSize span
    omega
  have hbound : cap p k w L q t * q + 4*t ≤ K*R := by
    apply (Nat.add_le_add (Nat.mul_le_mul_right q hcap) (Nat.mul_le_mul_left 4 ht')).trans
    exact le_of_eq (by unfold K; ring)
  have hK : K ≤ (N+2)^K :=
    Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) _)
  have hK' := Nat.mul_le_mul_right R hK
  unfold R at hK'
  rw [← Nat.pow_add] at hK'
  obtain ⟨legal,_,fit⟩ := RankOne.enough q (K+d) N P
  have hl' : logUnit N ≤ b := by simpa [b, wordBits,logUnit] using Nat.mul_le_mul_right (logUnit N) hc
  exact ⟨legal,hL.trans hl',hbound.trans_lt (hK'.trans_lt
    ((Nat.pow_le_pow_right (by omega) (by omega : K+d ≤ K+d+3+1)).trans_lt fit))⟩

def Uniform (e : F ≃ Fin q) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (s : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ), 0 < c ∧ 0 < D ∧
    ∀ u : ℕ, 0 < u → ∃ t : ℕ, (t:ℝ) ≤ D*(u:ℝ)^s ∧
    ∀ p k w L : ℕ, shape u p k w → 0 < k → 0 < w → 0 < L →
    ∃ C : Circuit F p k w (cap p k w L q t), C.Correct ∧ Placed C ∧
      C.seed = seed e (prefixSize p k w L) t ∧ C.gates.length ≤ t ∧
    ∀ N : ℕ, u ≤ N → p ≤ N → k ≤ N → w*L ≤ N → L ≤ logUnit N →
    let b := wordBits c N
    legalCode b (compile (kernel e)) ∧ cap p k w L q t * q + 4*C.gates.length < 2^b ∧
    ∀ (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin (w*L)) F),
    ∃ v steps, RAM.run (compile (kernel e)) steps (word b 0) (init e A B C) = some v ∧
      steps ≤ 43 + (q+p*k)*(8+8*q) + k*(w*L)*(20+q*20) + t*(13+q*4+q*q*12) ∧
      ∀ (i : Fin p) (j : Fin w) (l : Fin b) (h : l.val < L),
        Enc (Image.codec e) v (word b ((cap p k w L q t - p*w + i.val*w + j.val)*q)) l
          ((A * B) i ⟨_,chunkIndex j l h⟩)

theorem uniform {e : F ≃ Fin q} {shape : ℕ → ℕ → ℕ → ℕ → Prop} {s : ℝ}
    (h : Tapes e shape s) : Uniform e shape s := by
  obtain ⟨D,hD,h⟩ := h
  obtain ⟨c,hc,hc'⟩ := reserve (s := s) e hD
  refine ⟨c,D,hc,hD,fun u hu => ?_⟩
  obtain ⟨t,ht,hh⟩ := h u hu
  refine ⟨t,ht,fun p k w L hshape hk hw hl => ?_⟩
  obtain ⟨C,hseed,hplaced,hcor,hg,_⟩ := hh p k w hshape (prefixSize p k w L)
  refine ⟨C,hcor,hplaced,hseed,hg,fun N huN hp hkN hwN hL => ?_⟩
  intro b
  obtain ⟨legal,hl',hcap⟩ := hc' u t p k w L N hu ht huN hp hkN hwN hl hL
  have hfit : cap p k w L q t * q + 4*C.gates.length < 2^b := by unfold b; omega
  have hspan := legal.1
  rw [compile_length] at hspan
  refine ⟨legal,hfit,fun A B => ?_⟩
  obtain ⟨v,steps,hr,ht',hout⟩ := packet_run e A B C hcor hseed hg
    (Nat.zero_lt_of_lt (e 0).isLt) hk hw hl hl' hfit (Nat.lt_of_succ_lt hspan)
  refine ⟨v,steps,hr,ht',fun i j l hi => ?_⟩
  have h' := hout i j l hi
  rw [base, Image.codec_len, hplaced.2 i j] at h'
  exact h'

theorem accelerated (e : F ≃ Fin q) {η : ℝ} (hη : 0 < η) :
    Uniform e (fun u p k w => p ≤ u ∧ k ≤ Nat.sqrt (u-1)+1 ∧ w ≤ u) (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 ∧
    Uniform e (fun u p k w => p ≤ u ∧ k ≤ u ∧ w ≤ u^C) (1+(C:ℝ)+η/2) := by
  obtain ⟨hthin,C,hC,hηC,hwide⟩ := rectangular e hη
  exact ⟨uniform hthin,C,hC,hηC,uniform hwide⟩

end WMI.Packed.Packet

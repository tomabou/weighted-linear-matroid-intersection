import WMI.PackedArbitrary
import WMI.PackedImage
import WMI.RankOne

/-!
# The two fast rectangle kernels on an explicit memory image

This is a single finite program for a fixed field. The shape-dependent gate
tape and input planes are displayed explicitly, rather than admitted through
a possibly unsatisfiable precondition. The starting image is **not** the
cold input: this theorem does not charge its generation.
-/
namespace WMI.Packed.Kernel

open WMI.RAM WMI.Contract WMI.Packed.MatrixTape WMI.Packed.Tape

variable {F : Type} [Field F] {q : ℕ}

abbrev controller (e : F ≃ Fin q) := program (Image.codec e) (· + ·) (· * ·)

/-- Choose the width factor before dimensions and tape. -/
private theorem reserve (e : F ≃ Fin q) {D s : ℝ} (hD : 0 < D) :
    ∃ c : ℕ, 0 < c ∧ ∀ u N m g : ℕ, 0 < u → u ≤ N → m ≤ q+3*g →
      (g:ℝ) ≤ D*(u:ℝ)^s →
      let b := wordBits c N
      legalCode b (compile (controller e)) ∧ m*q + 4*g ≤ 2^b ∧ (controller e).span < 2^b := by
  let d := ⌈s⌉₊
  let M := ⌈D⌉₊
  let L := q*q+(3*q+4)*M
  let P := compile (controller e)
  refine ⟨RankOne.factor q (L+d) P, by unfold RankOne.factor; omega, ?_⟩
  intro u N m g hu huN hm hg b
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hg' : g ≤ M*u^d := by
    have h : (g:ℝ) ≤ (M:ℝ) * (u:ℝ)^d := by
      apply hg.trans
      rw [← Real.rpow_natCast]
      exact mul_le_mul (Nat.le_ceil D) (Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil s))
        (by positivity) (by positivity)
    exact_mod_cast h
  have hm' : m*q + 4*g ≤ L * u^d := by
    have h1 : 1 ≤ u^d := Nat.one_le_pow _ _ hu
    calc
      _ ≤ (q+3*g)*q + 4*g := Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
      _ = q*q+(3*q+4)*g := by ring
      _ ≤ q*q*u^d+(3*q+4)*(M*u^d) := Nat.add_le_add
        (by simpa using Nat.mul_le_mul_left (q*q) h1) (Nat.mul_le_mul_left _ hg')
      _ = L*u^d := by unfold L; ring
  have hL : L ≤ (N+2)^L :=
    Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) _)
  have hg'' := Nat.mul_le_mul hL (Nat.pow_le_pow_left (by omega : u ≤ N+2) d)
  rw [← Nat.pow_add] at hg''
  obtain ⟨legal,_,size⟩ := RankOne.enough q (L+d) N P
  refine ⟨legal, ?_, ?_⟩
  · exact hm'.trans (hg''.trans ((Nat.pow_le_pow_right (by omega) (by omega : L+d ≤ L+d+3+1)).trans size.le))
  · have hc := legal.1
    unfold P at hc
    rw [compile_length] at hc
    exact Nat.lt_of_succ_lt hc


/-- For each scale parameter u and permitted shape, choose a circuit once
for all data and all global word-size parameters N ≥ u. The start image
uses only the tape, the inputs and constants. -/
def Images (e : F ≃ Fin q) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (s : ℝ) : Prop :=
  ∃ (c : ℕ) (K : ℝ), 0 < c ∧ 0 < K ∧
    ∀ u : ℕ, 0 < u → ∀ p k w : ℕ, shape u p k w →
    ∃ (m : ℕ) (C : Circuit F p k w m), C.Correct ∧
    ∀ N : ℕ, u ≤ N →
    let b := wordBits c N
    legalCode b (compile (controller e)) ∧ m*q + 4*C.gates.length ≤ 2^b ∧
    ∀ (n : ℕ) (A : Matrix (Fin p) (Fin k) F) (B : Matrix (Fin k) (Fin n) F)
      (off L : ℕ),
      let v := fun i : Fin b => C.init A (slice w B off L i)
      let init := Image.start e C.gates v
      ∃ (t : State b) (steps : ℕ),
        RAM.run (compile (controller e)) steps (word b 0) init = some t ∧
        (steps:ℝ) ≤ K * (u:ℝ)^s ∧
        ∀ (a : Fin p) (j : Fin w) (i : Fin b), i.val < L →
          Enc (Image.codec e) t (base (Image.codec e) b (C.output a j)) i
            (if h : column off L j i < n then (A * B) a ⟨column off L j i, h⟩ else 0)

variable [Fintype F]

theorem images_of_budget (e : F ≃ Fin q) {shape : ℕ → ℕ → ℕ → ℕ → Prop} {s : ℝ}
    (hs : 0 ≤ s)
    (h : ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ budget : ℕ,
      (budget : ℝ) ≤ D * (u:ℝ)^s ∧ ∀ p k w : ℕ, shape u p k w → Sized F p k w budget) :
    Images e shape s := by
  obtain ⟨D,hD,hbudget⟩ := h
  obtain ⟨c,hc,hcap⟩ := reserve (s := s) e hD
  let Q := 13 + (q*4 + q*q*12)
  refine ⟨c,3 + D*(Q:ℝ),hc,by positivity, ?_⟩
  intro u hu p k w hp
  obtain ⟨g,hg,hmax⟩ := hbudget u hu
  obtain ⟨m,C,hm,hgood,hsize,_⟩ := hmax p k w hp
  have hq : Fintype.card F = q := by simpa using Fintype.card_congr e
  rw [hq] at hm
  refine ⟨m,C,hgood,fun N huN => ?_⟩
  intro b
  obtain ⟨hlegal,hfit,hspan⟩ := hcap u N m g hu huN hm hg
  have hfit' : m*q + 4*C.gates.length ≤ 2^b :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hsize) _).trans hfit
  refine ⟨hlegal,hfit',fun n A B off L => ?_⟩
  obtain ⟨t,steps,hr,ht,hout⟩ := Image.packet e C hgood A B off L hfit' hspan
  refine ⟨t,steps,hr,?_,hout⟩
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hu' := Real.one_le_rpow hu1 hs
  have hstep : steps ≤ 3 + g * Q :=
    ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsize) _)
  calc
    (steps:ℝ) ≤ 3 + (g:ℝ)*Q := by exact_mod_cast hstep
    _ ≤ 3 * (u:ℝ)^s + (D * (u:ℝ)^s) * Q :=
      add_le_add (by linarith) (mul_le_mul_of_nonneg_right hg (by positivity))
    _ = _ := by ring

/-- Unconditional loaded execution of both rectangular shapes on one fixed
interpreter with logarithmic words, all partial tiles and arbitrary field codes.
The width constant may differ between the two shape families. -/
theorem image_kernels (e : F ≃ Fin q) {η : ℝ} (hη : 0 < η) :
    Images e (fun u p k w => p ≤ u ∧ k ≤ Nat.sqrt (u-1)+1 ∧ w ≤ u) (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 ∧
    Images e (fun u p k w => p ≤ u ∧ k ≤ u ∧ w ≤ u^C) (1+(C:ℝ)+η/2) := by
  obtain ⟨⟨D,hd,hthin⟩,C,hc,hηc,E,he,hwide⟩ := arbitrary F hη
  refine ⟨images_of_budget e (by positivity) ⟨D,hd,fun u hu => ?_⟩,C,hc,hηc,
    images_of_budget e (by positivity) ⟨E,he,fun u hu => ?_⟩⟩
  · obtain ⟨g,hg,h⟩ := hthin u hu
    exact ⟨g,hg,fun p k w h₀ => h p k w h₀.1 h₀.2.1 h₀.2.2⟩
  · obtain ⟨g,hg,h⟩ := hwide u hu
    exact ⟨g,hg,fun p k w h₀ => h p k w h₀.1 h₀.2.1 h₀.2.2⟩

end WMI.Packed.Kernel

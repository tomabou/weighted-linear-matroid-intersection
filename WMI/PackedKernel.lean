import WMI.PackedFast

/-!
# A fixed flat RAM for both accelerated rectangular kernels

Theorems here quantify over arbitrary data, active lane counts and final
incomplete packets. Tape and packed input must already have been laid out.
The tape depends only on the block dimensions, never on matrix entries.
The interface does not treat cold-start preparation as free.
-/
namespace WMI.Packed.Kernel

open WMI.RAM WMI.Packed.MatrixTape WMI.Packed.Tape WMI.TensorSeeds
variable {F : Type} [Field F] {p k w i j m r n : ℕ}

def OnRAM (C : Circuit F p k w m) (budget : ℕ) : Prop :=
  ∀ (c : Codec F) (b n : ℕ) (A : Matrix (Fin p) (Fin k) F)
    (B : Matrix (Fin k) (Fin n) F) (off L pc : ℕ) (s : State b),
    Layout c m b → Loaded c s pc C.gates → m * c.symbols.length ≤ pc →
    pc + 4 * C.gates.length ≤ 2^b →
    s.reg 6 = word b pc → s.reg 7 = word b C.gates.length →
    (program c (· + ·) (· * ·)).span < 2^b →
    (∀ l : Fin b, l.val < L → Represents c s l (C.init A (slice w B off L l))) →
    ∃ (t : State b) (steps : ℕ),
      RAM.run (compile (program c (· + ·) (· * ·))) steps (word b 0) s = some t ∧
      steps ≤ 3 + budget * (13 + cost c) ∧ Preserves c m s t ∧
      ∀ (a : Fin p) (z : Fin w) (l : Fin b), l.val < L →
        Enc c t (base c b (C.output a z)) l
          (if e : column off L z l < n then (A * B) a ⟨column off L z l, e⟩ else 0)

theorem onRAM {C : Circuit F p k w m} (hc : C.Correct) {budget : ℕ}
    (hg : C.gates.length ≤ budget) : OnRAM C budget := by
  intro c b n A B off L pc s h ht lo hi hp hn hspan hin
  obtain ⟨t,he,hb,hf,hv⟩ := packet_run c C hc A B off L h ht lo hi hp hn hspan hin
  exact ⟨t,_,he,hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _),hf,hv⟩

private theorem inputs (hr : 0 < r) :
    i^n * k^n + k^n * j^n ≤ 2 * work i j k r n := by
  cases n with
  | zero => simp [work]
  | succ n =>
    rw [← mul_pow, ← mul_pow, Nat.mul_comm k j, work]
    have h := Nat.mul_le_mul_right ((i*k)^(n+1) + (j*k)^(n+1) + (i*j)^(n+1))
      (show 1 ≤ 2*r by omega)
    rw [Nat.one_mul] at h
    omega

/-- Number of wires and gates, plus an actual fixed RAM implementation on
the stated loaded-input ABI. Prepared tape occupies four words per gate;
one-hot bank storage uses q words per wire. -/
def Sized (F : Type) [Field F] [Fintype F] (p k w budget : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Circuit F p k w m), m ≤ Fintype.card F + 3 * budget ∧
    C.Correct ∧ C.gates.length ≤ budget ∧ OnRAM C budget

variable [Fintype F]

theorem from_recipe (R : Tensor.Recipe F i j k r) (hr : 0 < r) (n : ℕ) :
    Sized F (i^n) (k^n) (j^n) (work i j k r n) := by
  obtain ⟨C,hc,hg⟩ := Fast.circuit R n
  refine ⟨_,C,?_,hc,hg,onRAM hc hg⟩
  simp only [Fast.Inp, Build.Port, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have := inputs (i := i) (k := k) (j := j) (n := n) hr
  omega

def Family (F : Type) [Field F] [Fintype F] (i j k m : ℕ) (s : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ u : ℕ, 0 < u → ∃ n budget : ℕ,
    u ≤ m^n ∧ m^n < m*u ∧ (budget : ℝ) ≤ D * (u:ℝ)^s ∧
    Sized F (i^n) (k^n) (j^n) budget

theorem family {s : ℝ} (h : UniformKernel F i j k r m s)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) : Family F i j k m s := by
  have ha := area h.1 hi hj hk
  have hr : 0 < r := (Nat.mul_pos hi hj).trans_le ((le_max_left _ _).trans ha)
  obtain ⟨⟨R,_⟩,D,hD,hf⟩ := h
  refine ⟨D,hD,fun u hu => ?_⟩
  obtain ⟨n,h₀,h₁,h₂⟩ := hf u hu
  exact ⟨n,_,h₀,h₁,h₂,from_recipe R hr n⟩

/-- Both families use one interpreter for the field, for every shape, and
with an arbitrary exponent margin. This concerns the loaded-tape kernel,
not a cold program constructing all tapes from their dimensions. -/
theorem accelerated (F : Type) [Field F] [Fintype F] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, 0 < C ∧ 1 / (4 * (C:ℝ)) < η / 4 ∧ ∀ minimum : ℕ,
      (∃ m : ℕ, minimum < m ∧ 2 ≤ m ∧
        Family F (m^2) (m^2) m (m^2) (2+η/2)) ∧
      (∃ m : ℕ, minimum < m ∧ 2 ≤ m ∧
        Family F m (m^C) m m (1+(C:ℝ)+η/2)) := by
  obtain ⟨C,hC,hηC,h⟩ := TensorSeeds.accelerated F hη
  refine ⟨C,hC,hηC,fun minimum => ?_⟩
  obtain ⟨⟨u,_,h₁,h₂,h₃⟩,⟨v,_,h₄,h₅,h₆⟩⟩ := h minimum
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  exact ⟨⟨u,h₁,h₂,family h₃ (by positivity) (by positivity) hu⟩,
    ⟨v,h₄,h₅,family h₆ hv (by positivity) hv⟩⟩

#print axioms accelerated
end WMI.Packed.Kernel

import WMI.CostOuter
import WMI.CostSummary

/-!
# Instruction budget of the full-width outer program

An explicit reduction, not an implementation of the remaining kernel.
For polynomial and middle aspect ratios, the actual outer overhead and
any single-scale code refining the local Kernel interface have the desired
bound. The very-wide branch needs an independent filtered controller.
-/
namespace WMI.Cost.Full

open WMI.Contract WMI.Cold WMI.RAM WMI.Cost.Aspect
noncomputable section
variable {F : Type} [Field F] {r n d p q : ℕ} {a : Problem F r n} {η ε : ℝ}

def Mode (n r q : ℕ) : Prop := n ≤ r^(3*(q+4)) ∨ n.log2*n.log2 < r
def lanes (n r q : ℕ) : ℝ := if n ≤ r^(3*(q+4)) then 1 else L n

theorem extra_nat (hr : 0<r) (hn : r≤n) (d : ℕ) :
    Outer.extra r n d ≤ 300*(d+3)*logUnit n*n := by
  have hb := Boot.clocks_bound hr hn d
  have hd : Decode.clocks r +15 ≤ 52*n := by unfold Decode.clocks; omega
  have hk : (First.top r n d).log2 ≤ (d+3)*logUnit n :=
    (Nat.le_succ _).trans (Trace.lengthBits_le hn)
  have hm : Reset.clocks r n+8 ≤ 181*n := by unfold Reset.clocks; omega
  have hw := Nat.mul_le_mul hk hm
  have hu : 17*d+302 ≤ 119*(d+3)*logUnit n :=
    (by omega : 17*d+302 ≤ 119*(d+3)).trans (Nat.le_mul_of_pos_right _ (by unfold logUnit;omega))
  have hv := Nat.mul_le_mul_right n hu
  unfold Outer.extra
  linarith

theorem extra (hr : 0<r) (hn : r≤n) (m : Mode n r q) (hη : 0≤η) (p d : ℕ) :
    (Outer.extra r n d:ℝ) ≤ 300*((d:ℝ)+3)*L r^(p+1)*branch n r (p+1) (q+4) η := by
  have h : (Outer.extra r n d:ℝ) ≤ 300*((d:ℝ)+3)*L n*n := by
    unfold L
    exact_mod_cast extra_nat hr hn d
  have hl := L_pos n
  have hlr := L_pos r
  have hm : L n * (n:ℝ) ≤ branch n r (p+1) (q+4) η := by
    unfold branch
    split
    · exact mul_le_mul_of_nonneg_left (width_le_main _ hr hη) hl.le
    next long =>
      have mid := Or.resolve_left m long
      rw [ite_eq_left mid]
      have hn' : (n:ℝ) ≤ n*(r:ℝ) := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr)
      have hg : 0 ≤ aux n r (p+1) (q+4) := by unfold aux; positivity
      have hx : 0 ≤ main n r η / L n := by unfold main; positivity
      exact (mul_le_mul_of_nonneg_left (hn'.trans (le_add_of_nonneg_right hx)) hl.le).trans
        (le_add_of_nonneg_right hg)
  have hb := hm.trans (le_mul_of_one_le_left
    (le_trans (by positivity) hm) (one_le_pow₀ (L_ge r) (n := p+1)))
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 300*((d:ℝ)+3))
  linarith

theorem bill (ha : a.admissible d) (m : Mode n r q) (hη : 0≤η) (hη' : η ≤ 1/2)
    (p : ℕ) (c : Summary.Full ha) :
    L r^p * c.bill η (lanes n r q) ≤
      1200*((d:ℝ)+3)*L r^(p+1)*branch n r (p+1) (q+4) η := by
  unfold lanes
  split
  next h =>
    let T : Summary.Record ha q := .scalar h c
    have hT := Summary.Record.charge_le p T hη hη'
    exact (le_add_of_nonneg_left (by positivity :
      0 ≤ ((d+23+15*n+8*r:ℕ):ℝ))).trans hT
  next h =>
    let T : Summary.Record ha q := .packed (lt_of_not_ge h) (Or.resolve_left m h) c
    have hT := Summary.Record.charge_le p T hη hη'
    have hl := L_pos n
    have hx := L_pos r
    have hg : 0 ≤ aux n r (p+1) (q+4) := by unfold aux; positivity
    have hb : c.bill η (L n) ≤ T.base p η := le_add_of_nonneg_right hg
    exact ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ L r^p)).trans
      (le_add_of_nonneg_left (by positivity : 0 ≤ ((d+23+15*n+8*r:ℕ):ℝ)))).trans hT

/-- A uniform bound for the very same code and clock, provided its
single-scale command meets the Kernel interface. C is independent of
all dimensions, data and traces. No assertion that a Kernel exists. -/
theorem compiled {Q : ℕ} (e : F ≃ Fin Q) (hη : 0≤η) (hη' : η ≤ 1/2) (hε : 2*η < ε)
    (d p q M scratchExtra : ℕ) (solve : Cmd) :
    let code := compile (Outer.code d solve)
    let cword := factor code Q d (d+6+scratchExtra)
    0 < cword ∧ ∃ C : ℕ, 0<C ∧ ∀ r n : ℕ, ∀ a : Problem F r n, ∀ ha : a.admissible d,
      Mode n r q →
      let b := wordBits cword n
      let data := inputWords e a
      Outer.Kernel e ha b solve η (lanes n r q) ((M:ℝ)*L r^p) →
      legalCode b code ∧ data.length ≤ 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
      ∃ k t ans, run code k (word b 0) (Contract.initial data) = some t ∧
        Contract.output b r n t ans ∧ a.correct ans ∧ (k:ℝ) ≤ (C:ℝ)*n*(r:ℝ)^(3/2+ε) := by
  intro code cword
  let A := (300+1200*(M:ℝ))*((d:ℝ)+3)
  obtain ⟨D,hD,h⟩ := all_aspects (p+1) (q+4) hη hε A (by unfold A; positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt D
  refine ⟨factor_pos _ _ _ _,C,by exact_mod_cast hD.trans hC,?_⟩
  intro r n a ha m b data ker
  obtain ⟨legal,len,values,t,k,c,hr,ho,hv,hk⟩ := Outer.compiled ha e solve scratchExtra ker
  refine ⟨legal,len.le,values,k,t,c.answer,hr,ho,hv,hk.trans ?_⟩
  have he := extra ha.1 ha.2.1 m hη p d
  have hb := mul_le_mul_of_nonneg_left (bill ha m hη hη' p c) (Nat.cast_nonneg (α := ℝ) M)
  have hh := h r n ha.1 ha.2.1
  have hu : D * n * (r:ℝ)^(3/2+ε) ≤ (C:ℝ)*n*(r:ℝ)^(3/2+ε) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.le (by positivity)) (by positivity)
  refine le_trans ?_ (hh.trans hu)
  unfold A
  linarith

end
end WMI.Cost.Full


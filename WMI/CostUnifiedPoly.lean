import WMI.CostUnifiedEnough
import WMI.CostReducedBillPoly

/-! Common-width dispatcher with separate compact polynomial tariff.
Full-width solving retains the sharp logarithmic rank multiplier; the
very-wide solver may pay a fixed polynomial in rank and log(original n).
The wide cutoff pays the compact term linearly in the original width. -/
namespace WMI.Cost.UnifiedPoly
open WMI.RAM WMI.Contract WMI.Cold
open WMI.Cost.Trace WMI.Cost.Aspect WMI.Cost.Wide
open WMI.Cost.Unified (workExp overhead full_exec)
noncomputable section

variable {F : Type} [Field F] {Q : ℕ} {η : ℝ}
open WMI.Cost.UnifiedEnough (code)

def compactTariff (M j p n r : ℕ) : ℝ := (M:ℝ)*((r:ℝ)^j*L n^p)

def AtConditions (e : F ≃ Fin Q) (d p q M B spare jC pC MC : ℕ) (η : ℝ)
    (solve profile scale : Cmd) (P : Program) : Prop :=
  ∀ (r n : ℕ) (a : Problem F r n) (ha : a.admissible d), 2≤r →
    let b := wordBits (factor P Q d (workExp d q spare)) n
    (Full.Mode n r q →
      Nonempty (Outer.Kernel e ha b solve η (Full.lanes n r q) ((M:ℝ)*L r^p))) ∧
    (WideFull.Mode n r q →
      WideOuter.Producer e a d b profile ((B:ℝ)*L r^(p+1)*branch n r (p+1) (q+4) η) ∧
      Nonempty (WideOuter.Enough.Kernel e ha b scale η (compactTariff MC jC pC n r)))

theorem higher_clause (e : F ≃ Fin Q) (hη : 0≤η) (hη' : η ≤ 1/2)
    {ε : ℝ} (hε : 2*η<ε) (d p q M B spare jC pC MC : ℕ) (solve profile scale : Cmd)
    (P : Program) (hc : jC≤q) (h : AtConditions e d p q M B spare jC pC MC η solve profile scale P) :
    ∃ C : ℕ, RankGate.Clause e d ε (factor P Q d (workExp d q spare)) C
      (fun r => 2≤r) (code d q solve profile scale) := by
  obtain ⟨Z,hZ,poly⟩ := WideFull.bill_poly_uniform F pC
  let A := (300+3*((q:ℝ)+4)) + (300+1200*(M:ℝ)+MC*Z)*((d:ℝ)+3)+B
  obtain ⟨D,hD,hbound⟩ := all_aspects (p+1) (q+4) hη hε A (by unfold A; positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt D
  refine ⟨C, ?_⟩
  intro r n a ha hR b
  let data := inputWords e a
  have hr := ha.1
  have hn := ha.2.1
  have hv := ha.2.2.1
  obtain ⟨_,_,space,value,hQ⟩ := uniform e a P d (workExp d q spare) hn hv
  have hs : scratch r n < 2^b := (Nat.le_add_right _ _).trans_lt space
  have hdexp : d+6 ≤ workExp d q spare := (Nat.le_add_right _ _).trans (Nat.le_max_left _ _)
  have hbase : scratch r n+(n+2)^(d+6) < 2^b :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hdexp) _) space
  have hpp : (n+2)^(3*(q+4)) < 2^b :=
    ((Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)).trans (Nat.le_add_left _ _)).trans_lt space
  have hpow : r^(3*(q+4)) < 2^b := (Nat.pow_le_pow_left (by omega) _).trans_lt hpp
  have hlog : n.log2*n.log2 < 2^b := by
    have h₁ : n.log2*n.log2 ≤ n^2 := by
      simpa only [pow_two] using Nat.mul_le_mul (Nat.log2_le_self n) (Nat.log2_le_self n)
    have h₂ := Nat.pow_le_pow_left (by omega : n ≤ n+2) 2
    exact (h₁.trans (h₂.trans (Nat.pow_le_pow_right (by omega) (by omega)))).trans_lt hpp
  have hb := (First.capacity hr hn hv hbase value).prepare.bits
  let E := L r^(p+1)*branch n r (p+1) (q+4) η
  let T := ((300+1200*(M:ℝ)+MC*Z)*((d:ℝ)+3)+B)*E
  have hBr : (n:ℝ) ≤ branch n r (p+1) (q+4) η := Summary.Record.branch_ge _ _ hr hη
  have hE : 0≤E := mul_nonneg (by have := L_pos r; positivity) (le_trans (by positivity) hBr)
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hcostFull (mode : Full.Mode n r q) :
      ∃ t k ans, Exec (Outer.code d solve) (initial (b:=b) data) k t ∧
      output b r n t ans ∧ a.correct ans ∧ (k:ℝ) ≤ T := by
    obtain ⟨K⟩ := (h r n a ha hR).1 mode
    obtain ⟨t,k,c,h₁,h₂,h₃,h₄⟩ := full_exec ha K hbase value hQ.le
    have hf := Full.extra hr hn mode hη p d
    have hbill := mul_le_mul_of_nonneg_left (Full.bill ha mode hη hη' p c) hM
    have hf' : (Outer.extra r n d:ℝ) ≤ 300*((d:ℝ)+3)*E := by
      simpa only [E,mul_assoc] using hf
    have hg' : (M:ℝ)*(L r^p*c.bill η (Full.lanes n r q)) ≤ 1200*(M:ℝ)*((d:ℝ)+3)*E := by
      convert hbill using 1
      unfold E
      ring
    have he' : 0 ≤ (B:ℝ)*E := mul_nonneg hB hE
    refine ⟨t,k,c.answer,h₁,h₂,h₃,h₄.trans ?_⟩
    unfold T
    have hz : 0≤(MC:ℝ)*Z*((d:ℝ)+3)*E := by positivity
    linarith only [hf',hg',he',hz,show ((M:ℝ)*L r^p)*c.bill η (Full.lanes n r q) =
      (M:ℝ)*(L r^p*c.bill η (Full.lanes n r q)) by ring]
  have hcostWide (mode : WideFull.Mode n r q) :
      ∃ t k ans, Exec (WideOuter.Enough.code d profile scale) (initial (b:=b) data) k t ∧
      output b r n t ans ∧ a.correct ans ∧ (k:ℝ) ≤ T := by
    obtain ⟨prod,⟨K⟩⟩ := (h r n a ha hR).2 mode
    obtain ⟨t,k,s,ans,charge,h₁,h₂,h₃,hcard,case,h₄⟩ :=
      WideOuter.Enough.wide_exec ha prod K hbase value
    have hf := WideFull.base mode hr hn hcard p d hη
    have hf' : (WideOuter.extra r n d s.card:ℝ) ≤ 120*((d:ℝ)+3)*E := by
      simpa only [E,mul_assoc] using hf
    have nE : (n:ℝ)≤E := by
      unfold E
      exact hBr.trans (le_mul_of_one_le_left (le_trans (by positivity : (0:ℝ)≤n) hBr) (one_le_pow₀ (L_ge r)))
    have limit : compactTariff MC jC pC n r * charge ≤ (MC:ℝ)*Z*((d:ℝ)+3)*E := by
      rcases case with ⟨_,rfl⟩|⟨c,_,_,rfl⟩
      · rw [mul_zero]
        positivity
      · have h₀ := poly ha c mode hcard hη' hc
        have h₁ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) MC)
        have h₂ := mul_le_mul_of_nonneg_left nE (by positivity : 0≤(MC:ℝ)*Z*((d:ℝ)+3))
        unfold compactTariff
        linarith only [h₁,h₂,
          show (MC:ℝ)*((r:ℝ)^jC*L n^pC)*c.bill η = (MC:ℝ)*(((r:ℝ)^jC*L n^pC)*c.bill η) by ring]
    have hχ : 0 ≤ 1200*(M:ℝ)*((d:ℝ)+3)*E := by positivity
    have hEone : 1≤E := by
      unfold E
      exact (show (1:ℝ)≤(n:ℝ) by exact_mod_cast hr.trans_le hn).trans
        (hBr.trans (le_mul_of_one_le_left (le_trans (by positivity : (0:ℝ)≤n) hBr) (one_le_pow₀ (L_ge r))))
    have hslack : 8≤180*((d:ℝ)+3)*E := by nlinarith [mul_nonneg (show 0≤(d:ℝ)+3 by positivity) (show 0≤E-1 by linarith)]
    refine ⟨t,k,ans,h₁,h₂,h₃,h₄.trans ?_⟩
    unfold T
    have hrew : (B:ℝ)*L r^(p+1)*branch n r (p+1) (q+4) η = (B:ℝ)*E := by unfold E;ring
    rw [hrew]
    linarith only [hf',limit,hχ,hslack]
  obtain ⟨t,k,ans,h1,h2,h3,h4⟩ := AspectGate.dispatch_exec e hs.le hpow hlog hb hcostFull hcostWide
  refine ⟨t,k,ans,h1,h2,h3,?_⟩
  have hc := overhead r n q p hr hn hη
  have hactual : ((k+1:ℕ):ℝ) ≤ A*E := by
    have hc' : (AspectGate.clocks n q:ℝ)+259 ≤ (300+3*((q:ℝ)+4))*E := by
      simpa only [E,mul_assoc] using hc
    push_cast
    unfold A T at *
    linarith
  unfold E at hactual
  rw [←mul_assoc] at hactual
  refine (show (k:ℝ) ≤ ((k+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ k).trans ?_
  exact hactual.trans ((hbound r n hr hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.le (by positivity)) (by positivity)))

end
end WMI.Cost.UnifiedPoly


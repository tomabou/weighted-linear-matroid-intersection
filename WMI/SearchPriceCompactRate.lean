import WMI.SearchPriceAmbientWork
import WMI.SearchPricePreflightRate
import WMI.GXPreflightChamber

/-! Retained-ground prices use the original machine width.  The graph
may contain an additional rank-many dummy labels, so its cap is
`2*r²`, not `r²`. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.PivotCache.Rebase.Register WMI.Search
open WMI.GX WMI.GX.Net WMI.Search.Build.Rebase
noncomputable section
variable {r n N b cw nav extra h q : ℕ} {η time : ℝ}

theorem chamberFee_agrees (r n b : ℕ) : chamberFee r n b=Preflight.bill r n b := rfl

theorem preflight_ambient (hr : 0<r) (hn : r≤n) (hN : n≤N) (bits : b≤wordBits cw N)
    (additional : extra≤(14*Cuts.height r+8)*nav*r) :
    ((Preflight.bill r n b+extra:ℕ):ℝ)≤preflightFactor cw nav*L N*(n:ℝ) := by
  have ℓ := L_ge N
  have ℓ0 := L_pos N
  have ht : (Cuts.height r:ℝ)≤3*L N := by
    have q := (height_rank (r:=r) rfl).trans
      (mul_le_mul_of_nonneg_left (log_mono (hn.trans hN)) (by norm_num))
    linarith only [q]
  have w : (b:ℝ)≤(cw:ℝ)*L N := by unfold L;exact_mod_cast bits
  have v : (r:ℝ)*b≤(cw:ℝ)*L N*n := by
    have a := mul_le_mul (show (r:ℝ)≤n by exact_mod_cast hn) w
      (Nat.cast_nonneg (α:=ℝ) b) (Nat.cast_nonneg (α:=ℝ) n)
    convert a using 1;ring
  have navB : (extra:ℝ)≤50*(nav:ℝ)*L N*n := by
    refine (show (extra:ℝ)≤(14*(Cuts.height r:ℝ)+8)*nav*r by exact_mod_cast additional).trans ?_
    have a : 14*(Cuts.height r:ℝ)+8≤50*L N := by linarith only [ht,ℓ]
    have B := mul_le_mul (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) nav))
      (show (r:ℝ)≤n by exact_mod_cast hn)
      (Nat.cast_nonneg (α:=ℝ) r) (by positivity : 0≤50*L N*nav)
    convert B using 1;ring
  have core : (chamberFee r n b:ℝ)≤6000*(n:ℝ)+100*((Cuts.height r:ℝ)*n)+204*((r:ℝ)*b) := by
    exact_mod_cast chamber_fee_bound (b:=b) hr hn
  rw [←chamberFee_agrees]
  have hScale := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)
  have s : (n:ℝ)≤L N*n := le_mul_of_one_le_left (Nat.cast_nonneg _) ℓ
  have C : 0≤((cw:ℝ)*L N*n) := by positivity
  have D : 0≤((nav:ℝ)*L N*n) := by positivity
  unfold preflightFactor
  push_cast
  linarith only [core,navB,v,hScale,s,C,D]

def compactTrialConstant (q cw nav r N : ℕ) (time : ℝ) :=
  (preflightFactor cw nav+2*compactFactor q cw time)*(r:ℝ)^4*L N^3

theorem compactTrialConstant_nonneg (ht : 0≤time) :
    0≤compactTrialConstant q cw nav r N time := by
  have ℓ := L_pos N
  unfold compactTrialConstant preflightFactor compactFactor chargedFactor coefficientRate compactCoefficient
  positivity

variable {E K F₀ F₁ : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

theorem MobileLedger.compact_per (D : Map b) (enc : K ≃ Fin q) (left right : Cmd)
    (lo p base queue : ℕ) (pre : ℕ→ℕ) (X : MobileLedger A D enc left right lo base h 0 time η)
    (hη : 0≤η) (upperη : η≤1) (ht : 0≤time) (hb : 1<b) (bits : b≤wordBits cw N) (hr : r≤N)
    (sizes : A.q.labels.length≤2*r^2)
    (preBound : (pre h:ℝ)≤preflightFactor cw nav*L N*(r:ℝ)^2) :
    (Trials.per (D.dynamic A lo p base queue enc left right pre) h:ℝ)≤
      compactTrialConstant q cw nav r N time*Real.sqrt h := by
  have z := X.geometry false
  have E := X.compact D enc left right lo p base queue pre hη ht hb bits hr
  have ℓ := L_pos N
  have ℓ1 := L_ge N
  have ℓ3 : L N≤L N^3 := by
    rw [show L N^3=L N*(L N)^2 by ring]
    exact le_mul_of_one_le_right ℓ.le (one_le_pow₀ ℓ1)
  have r1 : (1:ℝ)≤r := by exact_mod_cast z.rank
  have rv : (r:ℝ)^η≤r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le r1 upperη
  have sq : Real.sqrt r≤r := by
    have B := Real.one_le_sqrt.mpr r1
    exact (le_mul_of_one_le_right (Real.sqrt_nonneg r) B).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg r))
  have width : (A.q.labels.length:ℝ)≤2*(r:ℝ)^2 := by exact_mod_cast sizes
  have sq2 : (r:ℝ)^2≤(r:ℝ)^4 := by
    rw [show (r:ℝ)^4=(r:ℝ)^2*(r:ℝ)^2 by ring]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ r1)
  have p0 : 0≤preflightFactor cw nav := by unfold preflightFactor;positivity
  have c0 : 0≤compactFactor q cw time := by
    unfold compactFactor chargedFactor coefficientRate compactCoefficient
    positivity
  have P : (pre h:ℝ)≤preflightFactor cw nav*(r:ℝ)^4*L N^3*Real.sqrt h := by
    refine preBound.trans ?_
    have S := z.sqrtOne
    calc
      _ ≤ preflightFactor cw nav*L N^3*(r:ℝ)^4 := by gcongr
      _ = preflightFactor cw nav*(r:ℝ)^4*L N^3 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) S
  have C : compactFactor q cw time*L N^3*
      ((A.q.labels.length:ℝ)*Real.sqrt r*(r:ℝ)^η)*Real.sqrt h
      ≤ (2*compactFactor q cw time)*(r:ℝ)^4*L N^3*Real.sqrt h := by
    calc
      _ ≤ compactFactor q cw time*L N^3*(2*(r:ℝ)^2*r*r)*Real.sqrt h := by gcongr
      _ = _ := by ring
  unfold compactTrialConstant
  linarith only [E,P,C]

end
end WMI.Search.Build.TrialRate

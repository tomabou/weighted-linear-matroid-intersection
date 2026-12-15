import WMI.PivotBankClock

/-! # Split the actual pivot/guard/optional-flush clock into two charges -/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Cost

noncomputable section

def flushFactor (g : ℕ) (D : ℝ) := D+4*(2*(g:ℝ)+86)

def flushRate (g : ℕ) (D η : ℝ) (r columns L : ℕ) :=
  flushFactor g D*columns*(r:ℝ)^(1+η)/L

/-- Save, restore and all eleven caller register spills are charged to
the same flush. Only the word-lane count of the original matrix is used. -/
theorem flush_clock {g r columns L k : ℕ} {D η : ℝ}
    (hr : 0<r) (hL : 0<L) (hc : 0<columns) (hη : 0≤η) (hlim : L≤logUnit columns)
    (bill : ((k+1:ℕ):ℝ)≤D*columns*(r:ℝ)^(1+η)/L) :
    ((flushBill g k+1:ℕ):ℝ) ≤ flushRate g D η r columns L := by
  let x := (columns:ℝ)*(r:ℝ)^(1+η)/L
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hp : (1:ℝ)≤(r:ℝ)^(1+η) := Real.one_le_rpow (by exact_mod_cast hr) (by linarith)
  have hl : (L:ℝ)≤4*columns := by exact_mod_cast hlim.trans (lane_log_nat _ hc)
  have hc' : (columns:ℝ)≤(columns:ℝ)*(r:ℝ)^(1+η) := le_mul_of_one_le_right (by positivity) hp
  have hx : (1:ℝ)/4≤x := by
    unfold x
    apply (le_div_iff₀ hL').mpr
    linarith
  have hd := mul_le_mul_of_nonneg_right hx (by positivity : (0:ℝ)≤4*(2*(g:ℝ)+86))
  have hb : ((k+1:ℕ):ℝ)≤D*x := by convert bill using 1; unfold x; ring
  have hbf : ((flushBill g k+1:ℕ):ℝ) = ((k+1:ℕ):ℝ)+(2*(g:ℝ)+86) := by
    unfold flushBill
    push_cast
    ring
  have hd' : 2*(g:ℝ)+86≤4*(2*(g:ℝ)+86)*x := by convert hd using 1 <;> ring
  rw [hbf]
  exact (add_le_add hb hd').trans (le_of_eq (by unfold flushRate flushFactor x;ring))

/-- The guard result from `maybeFlush_exec` is the only optional cost in
a pivot call. False genuinely incurs no matrix product and no extra
copy. True incurs one flush, with its separately charged workspace. -/
theorem event_split {g q r k columns L enter steps : ℕ} {D η : ℝ}
    (hr : 0<r) (hL : 0<L) (hc : 0<columns) (hη : 0≤η) (hlim : L≤logUnit columns)
    (branches : ((k+1<blockSize r) ∧ steps=probeBill g r+1) ∨
      ((k+1=blockSize r) ∧ ∃ f, steps=probeBill g r+(1+flushBill g f+1) ∧
        ((f+1:ℕ):ℝ)≤D*columns*(r:ℝ)^(1+η)/L)) :
    ((pivotTicks q g r k columns L enter+steps+1:ℕ):ℝ) ≤
      (ordinaryBill q g r k columns L enter:ℝ)+
        (if k+1=blockSize r then flushRate g D η r columns L else 0) := by
  rcases branches with ⟨hc',eq⟩|⟨hc',f,eq,bill⟩
  · rw [ite_eq_right (Nat.ne_of_lt hc'),add_zero,eq]
    exact_mod_cast (show pivotTicks q g r k columns L enter+(probeBill g r+1)+1≤
      ordinaryBill q g r k columns L enter by unfold ordinaryBill;omega)
  · rw [ite_eq_left hc',eq]
    have h := flush_clock (g:=g) hr hL hc hη hlim bill
    have decomp : ((pivotTicks q g r k columns L enter+(probeBill g r+(1+flushBill g f+1))+1:ℕ):ℝ) =
        (ordinaryBill q g r k columns L enter:ℝ)+(flushBill g f+1:ℕ) := by
      unfold ordinaryBill
      push_cast
      ring
    rw [decomp]
    exact add_le_add le_rfl h
end

end WMI.PivotCache.Bank


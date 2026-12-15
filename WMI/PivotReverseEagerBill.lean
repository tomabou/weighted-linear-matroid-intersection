import WMI.PivotReverseEager

/-! Charged rate of an actual eager update. Branch counts are its
observed receipts, not a second independent simulation. -/
namespace WMI.PivotCache.ReverseEager
open WMI.RAM WMI.Packed WMI.Cost

def pivotUnit (q g r n H : ℕ) : ℕ :=
  (268+63*q+24*q*q)*(r+Rows.parts n (2^H))*blockSize r+
    2*(g+32)+8+(Bank.probeBill g r+1)

noncomputable def flushUnit (q g r n H : ℕ) (D η : ℝ) : ℝ :=
  D*n*(r:ℝ)^(1+η)/(2^H:ℕ)+(3*g+130:ℕ)+CrossBlock.refreshCharge q r n H

theorem receipt_due {q g r n H live k : ℕ} {D η : ℝ}
    (P : Receipt q g r n H live D η k) :
    (k:ℝ)≤(Bank.probeBill g r+1:ℕ)+Bank.fires (blockSize r) live*flushUnit q g r n H D η := by
  cases P with
  | light h =>
    have ne : live+1≠blockSize r := h.ne
    rw [Bank.fires,ite_eq_right ne]
    push_cast
    simp
  | @heavy a b h prime tr =>
    rw [Bank.fires,ite_eq_left h]
    push_cast
    have htr : (b:ℝ)≤CrossBlock.refreshCharge q r n H := by exact_mod_cast tr
    unfold Bank.flushBill flushUnit
    push_cast at prime ⊢
    linarith only [prime,htr]

theorem pivot_due {F : Type} [Field F] {r n q g H k a f : ℕ} {D η : ℝ}
    (C : Cache F r (r+n)) (hr : 0<r)
    (sl : C.history.length<blockSize r) (ha : a<r+n) (hf : f<r+n)
    (R : Receipt q g r (r+n) H C.history.length D η k) :
    ((Bank.reverseBill q g r C.history.length (r+n) (2^H) a f+8+k+1:ℕ):ℝ) ≤
      (pivotUnit q g r (r+n) H:ℝ)+
      Bank.fires (blockSize r) C.history.length*flushUnit q g r (r+n) H D η := by
  have P := ReverseMove.charged (q:=q) (C:=C) hr (Nat.two_pow_pos H) ha hf
  have P' := P.trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt sl))
  have due := receipt_due R
  have bill : ((Bank.reverseBill q g r C.history.length (r+n) (2^H) a f+8+1:ℕ):ℝ)
      ≤ ((268+63*q+24*q*q)*(r+Rows.parts (r+n) (2^H))*blockSize r+2*(g+32)+8:ℕ) := by
    apply Nat.cast_le.mpr
    unfold Bank.reverseBill
    omega
  unfold pivotUnit
  push_cast at bill due ⊢
  linarith only [bill,due]

end WMI.PivotCache.ReverseEager

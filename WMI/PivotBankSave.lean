import WMI.PivotBank

/-! # Register frame for saving a resident packed image -/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed WMI.Cost

private theorem append (y : Reg) (xs ys : List Op)
    (a : Rows.saves y (block xs) = true) (b : Rows.saves y (block ys) = true) :
    Rows.saves y (block (xs ++ ys)) = true := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    simp only [block,Rows.saves,Bool.and_eq_true] at a
    exact Bool.and_eq_true _ _ |>.mpr ⟨a.1,ih a.2⟩

theorem save_saves (g : ℕ) (y : Reg) (hy₁ : y ≠ 89) (hy₂ : y ≠ 90)
    (hy₃ : y ≠ 185) (hy₄ : y ≠ 203) : Rows.saves y (block (save g)) = true := by
  have hp : Rows.saves y (block (AspectGate.power g)) = true := by
    induction g with
    | zero => simp [AspectGate.power,block,Rows.saves,Rows.silent,hy₃]
    | succ g ih =>
      rw [AspectGate.power]
      exact append y _ _ ih (by simp [block,Rows.saves,Rows.silent,hy₃])
  have hd : ∀ xs, Rows.saves y (block (dump xs)) = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [dump,block,Rows.saves,Rows.silent,ih,hy₂]
  apply append _ _ _ _ (hd regs)
  refine append _ _ _ (append _ _ _ ?_ hp) ?_
  · simp [move,block,Rows.saves,Rows.silent,hy₁,hy₂,hy₄]
  · simp [block,Rows.saves,Rows.silent,hy₂]

end WMI.PivotCache.Bank

import WMI.CostReducedArmWarm

/-! The compact export/refresh code does not consume the remaining-digit
count or either high original-profile pointer. -/
namespace WMI.Cost.WideOuter.Reduced
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.Cost
noncomputable section

private theorem app (j : Reg) (xs ys : List Op) :
    Rows.saves j (block (xs++ys))=(Rows.saves j (block xs) && Rows.saves j (block ys)) := by
  induction xs with
  | nil => rfl
  | cons a as ih=>simp [block,Rows.saves,ih,Bool.and_assoc]

private theorem power (g : ℕ) (x : Reg) (k : x≠185) : Rows.saves x (block (AspectGate.power g))=true := by
  induction g with
  | zero => simp [AspectGate.power,block,Rows.saves,Rows.silent,k]
  | succ g ih => simp [AspectGate.power,app,ih,block,Rows.saves,Rows.silent,k]

private theorem restore (g : ℕ) (x : Reg) (k : x=190 ∨ x=191 ∨ x=192) :
    Rows.saves x (block (Bank.restore g))=true := by
  rcases k with rfl|rfl|rfl <;>
    simp [Bank.restore,Bank.position,Bank.move,Bank.fill,Bank.regs,app,power,
      block,Rows.saves,Rows.silent]

theorem export_saved (q g : ℕ) (side : Bool) (x : Reg) (k : x=190 ∨ x=191 ∨ x=192) :
    Rows.saves x (ExportGrid.fromBank q g side)=true := by
  have go := ExportLane.preserves (q:=q) x
    (by rcases k with rfl|rfl|rfl <;> decide)
    (by rcases k with rfl|rfl|rfl <;> decide)
    (by rcases k with rfl|rfl|rfl <;> decide)
  have r := restore g x k
  rcases k with rfl|rfl|rfl <;> cases side <;>
    simp [ExportGrid.fromBank,ExportGrid.savedDest,ExportGrid.start,ExportGrid.grid,ExportGrid.nextRow,
      ExportGrid.columns,ExportGrid.cell,Seed.start,Cold.boot,Bank.position,Bank.move,
      app,power,Rows.saves,Rows.silent,block,r,go]

variable {F : Type} [Field F] {q : ℕ} {e : F ≃ Fin q}

theorem rebase_saved (g : ℕ) (x : Reg) (k : x=190 ∨ x=191 ∨ x=192) :
    Rows.saves x (Rebase.bank e g)=true := by
  have K : x.val < 88 ∨ 121 < x.val := by rcases k with rfl|rfl|rfl <;> decide
  have K₂ : x.val < 239 ∨ 243 < x.val := by rcases k with rfl|rfl|rfl <;> decide
  have ne (y : Reg) (hy : 88≤y.val ∧ y.val≤121) : x≠y := by
    intro eq;subst x;omega
  have tail := WMI.GX.Bits.Index.untouched x (by omega)
  have loc := Locate.saves x K₂
  have body : Rows.saves x (Rebase.code e)=true := by
    simp [Rebase.code,Rebase.scan,Rebase.line,Rebase.sweep,Rebase.cell,Rebase.put,Rebase.select,
      Rebase.setupRows,Rebase.beginRow,Rebase.finishRow,Rebase.next,Rebase.setup,
      block,Rows.saves,Rows.silent,tail,loc,ne 88 (by decide),ne 89 (by decide),ne 90 (by decide),
      ne 91 (by decide),ne 92 (by decide),ne 93 (by decide),ne 94 (by decide),ne 95 (by decide),
      ne 96 (by decide),ne 97 (by decide),ne 98 (by decide),ne 99 (by decide),
      ne 110 (by decide),ne 111 (by decide),ne 112 (by decide),ne 113 (by decide),ne 114 (by decide)]
  have S : Rows.saves x (block (Bank.save g))=true :=
    Bank.save_saves g x (by rcases k with rfl|rfl|rfl <;> decide)
      (by rcases k with rfl|rfl|rfl <;> decide) (by rcases k with rfl|rfl|rfl <;> decide)
      (by rcases k with rfl|rfl|rfl <;> decide)
  simp [Rebase.bank,Rows.saves,restore g x k,body,S]

end
end WMI.Cost.WideOuter.Reduced

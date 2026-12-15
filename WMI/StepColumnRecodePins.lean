import WMI.StepColumnRecode

/-! The recoder does not use middle control slots. These free native
registers can back up the real three outer-control registers while
the transpose uses its own r190. -/
namespace WMI.StepTranspose.ColumnRecode
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache

theorem saves (q : ℕ) (j : Reg) (h : 100≤j.val ∧ j.val<150) :
    Rows.saves j (code q)=true := by
  have ne (x : Reg) (hx : x.val<100 ∨ 150≤x.val) : j≠x := by intro E;subst x;omega
  have step := IndexCopy.saves j (Or.inl (by omega)) (ne 206 (by decide))
    (ne 208 (by decide)) (ne 209 (by decide)) (ne 210 (by decide))
  have mk := Position.init_saves j (Or.inr (Or.inr (by omega)))
  have packets := packet_saves j (by omega)
  have col := PriorityColumns.main_saves q j ⟨by omega,by omega⟩
  simp [code,ColumnRelative.installCode,ColumnRelative.code,ColumnRelative.setup,
    ColumnRelative.installBoot,ColumnCommit.code,ColumnCommit.boot,
    WMI.Cost.WideOuter.ReducedCopy.code,WMI.Cost.WideOuter.ReducedCopy.body,
    Rows.saves,Rows.silent,block,step,mk,packets,col,
    ne 185 (by decide),ne 186 (by decide),ne 205 (by decide),ne 206 (by decide),
    ne 207 (by decide),ne 208 (by decide),ne 209 (by decide),ne 95 (by decide),
    ne 97 (by decide),ne 99 (by decide),ne 150 (by decide),ne 151 (by decide),
    ne 152 (by decide),ne 153 (by decide),ne 154 (by decide),ne 155 (by decide)]

end WMI.StepTranspose.ColumnRecode

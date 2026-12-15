import WMI.TensorGaussInverse

/-! Extension of the inverse register frame to the high saved placement
registers used by the skinny coefficient builder. -/
namespace WMI.TensorPrune.GaussControl
open WMI.RAM WMI.Packed
variable {F : Type} [Field F] {q : ℕ}

theorem inverse_saves (e : F ≃ Fin q) {z : Reg} (hz : 219<z.val) (ha : z≠250) (hb : z≠251) :
    Rows.saves z (inverseCode e)=true := by
  have ne (r : Reg) (hr : r.val≤219) : z≠r := by
    intro E
    rw [E] at hz
    omega
  simp [inverseCode,inversePrep,inverseEnd,block,Rows.saves,Rows.silent,loop_saves e (.inr hz),ha,hb,
    ne 100 (by decide),ne 101 (by decide),ne 102 (by decide),ne 103 (by decide),
    ne 104 (by decide),ne 105 (by decide),ne 106 (by decide),ne 107 (by decide),
    ne 108 (by decide),ne 109 (by decide),ne 171 (by decide),ne 172 (by decide),
    ne 162 (by decide),ne 163 (by decide),ne 174 (by decide),ne 175 (by decide),ne 188 (by decide)]

end WMI.TensorPrune.GaussControl

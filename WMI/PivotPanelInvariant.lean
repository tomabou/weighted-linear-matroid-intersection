import WMI.PivotPanelInterface

/-! # Immutable packed factors carried through a succession of flush panels -/
namespace WMI.PivotCache.PanelInvariant
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache.PlaneFlush

variable {F : Type} [Field F] {b q r n N lease addr ds scratch L packets pL sL pR sR scale : ℕ}
variable {s t : State b} {off : Word b} (enc : F ≃ Fin q) (C : Cache F r n)

omit [Field F] in
private theorem keep (base : ℕ) (hf : base+q ≤ addr) (hAddr : addr ≤ scratch)
    (hOff : scratch+q ≤ off.val)
    (frame : PanelKernel.Frame s t off.val lease addr ds r scratch q)
    (i : Fin b) {x : F} (H : Enc (Image.codec enc) s (word b base) i x) :
    Enc (Image.codec enc) t (word b base) i x := by
  intro z
  have hb := (enc z).isLt
  have hfit := off.isLt
  have eq : slot (Image.codec enc) (word b base) z = word b (base+(enc z).val) := wAdd _ _
  have ha : (slot (Image.codec enc) (word b base) z).val < addr := by
    rw [eq,word_exact (by omega)]
    omega
  unfold hit
  rw [frame _ (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))]
  exact H z

theorem factors_frame {off lease : ℕ} (h : PanelCallback.Source enc C s L packets pL sL pR sR)
    (hl : pL+r*sL ≤ addr) (hr : pR+C.history.length*sR ≤ addr)
    (hsl : C.history.length*q ≤ sL) (hsr : packets*q ≤ sR)
    (hAddr : addr ≤ scratch) (hOff : scratch+q ≤ off) (ho : off < 2^b)
    (frame : PanelKernel.Frame s t off lease addr ds r scratch q) :
    PanelCallback.Source enc C t L packets pL sL pR sR := by
  let offW : Word b := ⟨off,ho⟩
  have hf : PanelKernel.Frame s t offW.val lease addr ds r scratch q := frame
  constructor
  · intro i k l hl'
    have hi := Nat.mul_le_mul_right sL (Nat.succ_le_of_lt i.isLt)
    have hk := Nat.mul_le_mul_right q (Nat.succ_le_of_lt k.isLt)
    rw [Nat.succ_mul] at hi hk
    exact keep enc _ (by omega) hAddr hOff hf l (h.left i k l hl')
  · intro k j l hr'
    have hk := Nat.mul_le_mul_right sR (Nat.succ_le_of_lt k.isLt)
    have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hk hj
    exact keep enc _ (by omega) hAddr hOff hf l (h.right k j l hr')

/-- A physical input frame covers all factor planes and all user data
outside both the patch's working block and the relocated scratch lease. -/
theorem frame_trans {u : State b}
    (h : PanelKernel.Frame s t off.val lease addr ds r scratch q)
    (k : PanelKernel.Frame t u off.val lease addr ds r scratch q) :
    PanelKernel.Frame s u off.val lease addr ds r scratch q :=
  fun p hp ht hi => (k p hp ht hi).trans (h p hp ht hi)

end WMI.PivotCache.PanelInvariant


import WMI.PivotPanelHeader
import WMI.PivotPanelKernel

/-!
# One full callback from the resident dictionary and its two factor arrays

This callback reads no temporary data from previous panels. Its only
persistent inputs are high registers, the original factor arrays and
the current partially updated dictionary. It gathers the selected
operands into a reusable arena and computes then commits one panel.
-/
namespace WMI.PivotCache.PanelCallback
open WMI.RAM WMI.Contract WMI.Packed WMI.PivotCache.PanelHeader WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q r n addr scratch cols packets L ds done : ℕ}
    {pL sL pR sR u k : ℕ} {s t : State b} {enc : F ≃ Fin q} {C : Cache F r n}
    {off : Word b}

def High (cmd : Cmd) := ∀ z : Reg, 199 ≤ z.val → z ≠ 254 → Rows.saves z cmd = true

structure Room (q r k packets pL sL pR sR addr ds scratch offset : ℕ) : Prop where
  rows : 0 < r
  leftStride : k*q ≤ sL
  rightStride : packets*q ≤ sR
  dstStride : packets*q ≤ ds
  leftFit : pL+r*sL ≤ addr
  rightFit : pR+k*sR ≤ addr
  dstFit : addr+ds+r*ds ≤ scratch
  scratchFit : scratch+q ≤ offset

structure Source (e : F ≃ Fin q) (C : Cache F r n) (s : State b)
    (L packets pL sL pR sR : ℕ) : Prop where
  left : ∀ (i : Fin r) (k : Fin C.history.length) (l : Fin b), l.val < L →
      Enc (Image.codec e) s (word b (pL+i.val*sL+k.val*q)) l (C.left i k)
  right : ∀ (k : Fin C.history.length) (j : Fin packets) (l : Fin b), l.val < L →
      Enc (Image.codec e) s (word b (pR+k.val*sR+j.val*q)) l
        (Gather.rightOperand C 0 L packets l k j)

noncomputable def price (time α : ℝ) (q u r k cols : ℕ) :=
  12+(GatherReady.ticks q r k cols+PanelKernel.price time α q u r cols)

theorem price_mono (time α : ℝ) (q u r k : ℕ) {x y : ℕ} (h : x ≤ y) :
    price time α q u r k x ≤ price time α q u r k y := by
  have hc := PanelKernel.price_mono time α q u r h
  have hG : GatherReady.ticks q r k x ≤ GatherReady.ticks q r k y := by
    unfold GatherReady.ticks
    gcongr
  unfold price
  omega

def Pass (e : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop)
    (α : ℝ) (cmd : Cmd) (cw space : ℕ) (time : ℝ) : Prop :=
  ∀ N b u r n cols : ℕ, ∀ C : Cache F r n, wordBits cw N ≤ b →
    0 < u → u ≤ N+2 → bank r C.history.length cols ≤ (N+2)^g →
    shape u r C.history.length cols →
    legalCode b (compile cmd) ∧
    ∀ (s : State b) (off : Word b) (L packets pL sL pR sR addr ds done scratch : ℕ),
      off.val ≤ (N+2)^g → ∀ (hL : 0 < L) (hb : L ≤ b),
      (∀ j : Fin n, j.val/L < packets) → done+cols ≤ packets → 0 < cols →
      Room q r C.history.length packets pL sL pR sR addr ds scratch off.val →
      Persistent s off pL sL pR sR u C.history.length addr r scratch ds →
      s.reg 205 = word b done → s.reg 208 = word b cols →
      StateOf e C s hL hb addr ds done → Source e C s L packets pL sL pR sR →
      ∃ t k, Exec cmd s k t ∧ RAM.run (compile cmd) (k+1) (word b 0) s = some t ∧
        k+1 ≤ price time α q u r C.history.length cols ∧
        PanelKernel.Frame s t off.val ((N+2)^space) addr ds r scratch q ∧
        StateOf e C t hL hb addr ds (done+cols)

def Family (e : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (α : ℝ) : Prop :=
  ∃ (cmd : Cmd) (cw space : ℕ) (time : ℝ), 0 < cw ∧ 0 < time ∧ High cmd ∧
    Pass e g shape α cmd cw space time

end WMI.PivotCache.PanelCallback

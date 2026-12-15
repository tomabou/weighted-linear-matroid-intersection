import WMI.PivotPanelInvariant
import WMI.PivotPanelCallback
import WMI.PackedDriveWidth

/-!
# Full physical flush from resident packed factors

One fixed callback and one fixed outer loop gather, multiply and patch
successive panels. The active list is dropped after the last real write.
The invariant preserves all resident factor planes and addresses, the
untouched dictionary complement, and physical memory outside the lease.
-/
namespace WMI.PivotCache.PackedFlush
open WMI.RAM WMI.Contract WMI.Packed WMI.PivotCache.PlaneFlush
open WMI.PivotCache.PanelHeader WMI.PivotCache.PanelInvariant

variable {F : Type} [Field F] {b q r n packets width L pL sL pR sR addr ds scratch N cw space g u : ℕ}
variable {s : State b} {off : Word b}

def Pass (enc : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop)
    (α : ℝ) (cmd : Cmd) (cw space : ℕ) (time : ℝ) : Prop :=
  ∀ N b u r n packets width : ℕ, ∀ C : Cache F r n, wordBits cw N ≤ b →
    0 < u → u ≤ N+2 → 0 < width → packets < 2^b → width < 2^b →
    bank r C.history.length width ≤ (N+2)^g →
    (∀ cols, 0 < cols → cols ≤ width → shape u r C.history.length cols) →
    legalCode b (compile cmd) ∧
    ∀ (s : State b) (off : Word b) (L pL sL pR sR addr ds scratch : ℕ),
      off.val ≤ (N+2)^g → ∀ (hL : 0 < L) (hb : L ≤ b),
      (∀ j : Fin n, j.val/L < packets) →
      PanelCallback.Room q r C.history.length packets pL sL pR sR addr ds scratch off.val →
      Persistent s off pL sL pR sR u C.history.length addr r scratch ds →
      s.reg 206 = word b packets → s.reg 207 = word b width →
      StateOf enc C s hL hb addr ds 0 → PanelCallback.Source enc C s L packets pL sL pR sR →
      ∃ t ticks, Exec cmd s ticks t ∧ RAM.run (compile cmd) (ticks+1) (word b 0) s = some t ∧
        ticks+1 ≤ 5+(8+PanelCallback.price time α q u r C.history.length width)*Rows.parts packets width ∧
        PanelKernel.Frame s t off.val ((N+2)^space) addr ds r scratch q ∧
        t.reg 85 = word b 0 ∧ StateOf enc C.flush t hL hb addr ds 0

def High (cmd : Cmd) := ∀ z : Reg, 211 ≤ z.val → z ≠ 254 → Rows.saves z cmd = true

private theorem flush_high {cmd : Cmd} (H : PanelCallback.High cmd) :
    High (PanelWalk.flush cmd) := by
  intro z hz he
  have hn (a : Reg) (h : a.val < 211) : z ≠ a := by intro e; subst a; omega
  simp [PanelWalk.flush,PanelWalk.runPanels,PanelWalk.init,PanelWalk.loop,PanelWalk.body,
    PanelWalk.choose,PanelWalk.probe,PanelWalk.move,reset,Rows.saves,Rows.silent,block,
    H z (by omega) he,hn 205 (by decide),hn 206 (by decide),hn 208 (by decide),
    hn 209 (by decide),hn 210 (by decide),hn 85 (by decide)]

def Family (enc : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (α : ℝ) : Prop :=
  ∃ (cmd : Cmd) (cw space : ℕ) (time : ℝ), 0 < cw ∧ 0 < time ∧ High cmd ∧ Pass enc g shape α cmd cw space time

private theorem source_mem (enc : F ≃ Fin q) {C : Cache F r n} {t : State b}
    (hm : s.mem = t.mem) (H : PanelCallback.Source enc C s L packets pL sL pR sR) :
    PanelCallback.Source enc C t L packets pL sL pR sR := by
  have copy {p : Word b} {i : Fin b} {x : F} (h : Enc (Image.codec enc) s p i x) :
      Enc (Image.codec enc) t p i x := by
    intro z
    unfold hit
    rw [← hm]
    exact h z
  exact ⟨fun i k l h => copy (H.left i k l h),fun k j l h => copy (H.right k j l h)⟩

theorem family (enc : F ≃ Fin q) {shape : ℕ → ℕ → ℕ → ℕ → Prop} {α : ℝ}
    (K : PanelCallback.Family enc g shape α) : Family enc g shape α := by
  obtain ⟨cmd,cw,space,time,hcw,htime,hHigh,hPass⟩ := K
  let P := compile (PanelWalk.flush cmd)
  let c := RankOne.factor q 0 P
  refine ⟨PanelWalk.flush cmd,cw+c,space,time,by omega,htime,flush_high hHigh,?_⟩
  intro N b u r n packets width C hb hu huN hwidth hpackets hwidthFit hbank hshape
  obtain ⟨hLegal,_,_⟩ := RankOne.enough q 0 N P
  have hWide : wordBits c N ≤ b := by
    have h := Nat.mul_le_mul_right (Nat.log2 (N+2)+1) (show c≤cw+c by omega)
    exact h.trans hb
  have hCode := DriveWidth.legal_up hWide hLegal
  refine ⟨hCode,?_⟩
  intro initial off L pL sL pR sR addr ds scratch hOff hL hLb hpacks room Hstate hRemain hSize hState hSource
  let Lease := (N+2)^space
  let Inv (done : ℕ) (s : State b) : Prop :=
    StateOf enc C s hL hLb addr ds done ∧
    Persistent s off pL sL pR sR u C.history.length addr r scratch ds ∧
    PanelCallback.Source enc C s L packets pL sL pR sR ∧
    PanelKernel.Frame initial s off.val Lease addr ds r scratch q
  have hInv : Inv 0 initial := ⟨hState,Hstate,hSource,fun _ _ _ _ => rfl⟩
  have hStable : PanelWalk.Stable Inv := by
    intro d v w hm hr hi
    obtain ⟨hS,hP,hF,hFrame⟩ := hi
    have hMem : StateOf enc C w hL hLb addr ds d := by
      intro i j z
      unfold hit
      rw [← hm]
      exact hS i j z
    have hh (z : Reg) (hz : PanelWalk.Free z) : w.reg z = v.reg z := (hr z hz).symm
    exact ⟨hMem,⟨(hh 255 (by unfold PanelWalk.Free; decide)).trans hP.offset,(hh 216 (by unfold PanelWalk.Free; decide)).trans hP.left,
      (hh 217 (by unfold PanelWalk.Free; decide)).trans hP.left_stride,(hh 218 (by unfold PanelWalk.Free; decide)).trans hP.right,
      (hh 219 (by unfold PanelWalk.Free; decide)).trans hP.right_stride,(hh 220 (by unfold PanelWalk.Free; decide)).trans hP.scale,
      (hh 221 (by unfold PanelWalk.Free; decide)).trans hP.active,(hh 212 (by unfold PanelWalk.Free; decide)).trans hP.dest,
      (hh 213 (by unfold PanelWalk.Free; decide)).trans hP.rows,(hh 214 (by unfold PanelWalk.Free; decide)).trans hP.scratch,
      (hh 215 (by unfold PanelWalk.Free; decide)).trans hP.dst_stride⟩,
      source_mem enc hm hF,fun p h₁ h₂ h₃ => (congrFun hm p).symm.trans (hFrame p h₁ h₂ h₃)⟩
  let cost := PanelCallback.price time α q u r C.history.length width
  have step : ∀ done rem (v : State b), done+rem=packets → 0 < rem →
      PanelWalk.Picked v done rem width → Inv done v →
      ∃ w k, Exec cmd v k w ∧ k ≤ cost ∧ Inv (done+min rem width) w := by
    intro done rem v he hrem hp hv
    let cols := min rem width
    have hcols : 0 < cols := by unfold cols; omega
    have hcols' : cols ≤ width := Nat.min_le_right _ _
    have hbank' : bank r C.history.length cols ≤ (N+2)^g :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcols') _).trans hbank
    have hb' : wordBits cw N ≤ b := (Nat.mul_le_mul_right _ (by omega : cw≤cw+c)).trans hb
    obtain ⟨_,hCall⟩ := hPass N b u r n cols C hb' hu huN hbank' (hshape cols hcols hcols')
    obtain ⟨a,ticks,ex,_,hTicks,hframe,hstate⟩ := hCall v off L packets pL sL pR sR addr ds done scratch
      hOff hL hLb hpacks (by unfold cols; omega) hcols room hv.2.1 hp.cur.pos hp.selected hv.1 hv.2.2.1
    have hn : ticks ≤ cost := by
      exact (Nat.le_succ _).trans (hTicks.trans (PanelCallback.price_mono time α q u r _ hcols'))
    have frac (z : Reg) (hz : z.val = 255 ∨ (212 ≤ z.val ∧ z.val ≤ 221)) : a.reg z = v.reg z :=
      Rows.saved ex z (hHigh z (by omega) (by intro eq; rw [eq] at hz; omega))
    have hp' := hv.2.1
    have hpersist : Persistent a off pL sL pR sR u C.history.length addr r scratch ds :=
      ⟨(frac 255 (by decide)).trans hp'.offset,(frac 216 (by decide)).trans hp'.left,
        (frac 217 (by decide)).trans hp'.left_stride,(frac 218 (by decide)).trans hp'.right,
        (frac 219 (by decide)).trans hp'.right_stride,(frac 220 (by decide)).trans hp'.scale,
        (frac 221 (by decide)).trans hp'.active,(frac 212 (by decide)).trans hp'.dest,
        (frac 213 (by decide)).trans hp'.rows,(frac 214 (by decide)).trans hp'.scratch,
        (frac 215 (by decide)).trans hp'.dst_stride⟩
    have hSource := factors_frame enc C hv.2.2.1 room.leftFit room.rightFit room.leftStride room.rightStride
      (by have := room.dstFit; omega) room.scratchFit off.isLt hframe
    exact ⟨a,ticks,ex,hn,hstate,hpersist,hSource,frame_trans hv.2.2.2 hframe⟩
  have hF : PanelWalk.Frame cmd :=
    ⟨hHigh 205 (by decide) (by decide),hHigh 206 (by decide) (by decide),
      hHigh 207 (by decide) (by decide),hHigh 208 (by decide) (by decide),hHigh 209 (by decide) (by decide)⟩
  obtain ⟨t,steps,hExec,hTicks,_,hFin⟩ :=
    PanelWalk.run_exec cmd cost packets width hF Inv hStable step hRemain hSize hInv hpackets hwidthFit hwidth
  obtain ⟨final,hRet,hzero,hmem,hEnd⟩ := commit enc C hpacks hFin.1
  have ex : Exec (PanelWalk.flush cmd) initial (steps+1) final := .seq hExec hRet
  have hspan := hCode.1
  change (compile (PanelWalk.flush cmd)).length < 2^b at hspan
  rw [compile_length] at hspan
  dsimp [cost] at hTicks
  exact ⟨final,steps+1,ex,ex.run_compile (by omega),by omega,
    fun a h₁ h₂ h₃ => (congrFun hmem a).trans (hFin.2.2.2 a h₁ h₂ h₃),hzero,hEnd⟩

/-- Two complete, executable flush families on resident packed states. -/
theorem accelerated (enc : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0 < η) :
    Family enc g (fun u p l w => p≤u ∧ l≤Nat.sqrt (u-1)+1 ∧ w≤u) (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1/(4*(C:ℝ)) < η/4 ∧
      Family enc g (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) (1+(C:ℝ)+η/2) := by
  obtain ⟨thin,C,hC,hn,wide⟩ := PanelCallback.accelerated enc g hη
  exact ⟨family enc thin,C,hC,hn,family enc wide⟩

end WMI.PivotCache.PackedFlush


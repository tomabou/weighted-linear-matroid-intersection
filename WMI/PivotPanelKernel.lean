import WMI.PackedDispatch
import WMI.PivotPlaneFlush

/-!
# A packed panel: actual accelerated multiplication followed by an in-place patch

The initial operands are the packet window gathered into the leased scratch
space. The output pointer and its physical row stride are computed by the
numeric command, not inputs. The patch changes a strided region in the
dictionary below the lease and touches one separate scratch packet.
-/
namespace WMI.PivotCache.PanelKernel
open WMI.RAM WMI.Contract WMI.Packed WMI.PivotCache.PlaneRect WMI.PivotCache.PlaneFlush
variable {F : Type} [Field F] {b q r n addr scratch cols packets L ds done : ℕ}
    {s t : State b} {enc : F ≃ Fin q} {C : Cache F r n}

structure Patch (s : State b) (dst scratch r cols ds : ℕ) : Prop where
  left : s.reg 140 = word b dst
  dStride : s.reg 142 = word b ds
  rows : s.reg 144 = word b r
  cols : s.reg 145 = word b cols
  temp : s.reg 146 = word b scratch
  one : s.reg 147 = word b 1

def Frame (s t : State b) (off lease addr ds r scratch q : ℕ) :=
  ∀ x : Word b, (x.val < addr ∨ addr+r*ds ≤ x.val) →
    (x.val < scratch ∨ scratch+q ≤ x.val) → (x.val < off ∨ off+lease ≤ x.val) →
    t.mem x = s.mem x

def High (cmd : Cmd) := ∀ z : Reg, 160 ≤ z.val → z ≠ 254 → Rows.saves z cmd = true

theorem patch_high (e : F ≃ Fin q) : High (afterProduct e) := by
  intro z h _
  have hn (a : Reg) (ha : a.val < 160) : z ≠ a := by intro e; subst a; omega
  simp [afterProduct,stitch,rect,row,rowSetup,line,bump,rowStep,Rows.saves,Rows.silent,block,
    PlaneCell.saves e z (by omega) (by omega),hn 140 (by decide),hn 141 (by decide),
    hn 143 (by decide),hn 144 (by decide),hn 148 (by decide),hn 149 (by decide),
    hn 150 (by decide),hn 151 (by decide)]

theorem baseline {off lease : ℕ} {hL : 0 < L} {hb : L ≤ b}
    (hpack : ∀ j : Fin n, j.val/L < packets)
    (hds : packets*q ≤ ds) (ha : addr+r*ds ≤ off) (ho : off ≤ 2^b)
    (base : StateOf enc C s hL hb addr ds done) (frame : Load.Outside s t off lease) :
    StateOf enc C t hL hb addr ds done := by
  intro x y z
  have hrow := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt x.isLt)
  rw [Nat.succ_mul] at hrow
  have hcol := Nat.mul_le_mul_right q (Nat.succ_le_of_lt (hpack y))
  rw [Nat.succ_mul] at hcol
  have hz := (enc z).isLt
  have hc : addr+x.val*ds+y.val/L*q+(enc z).val < off := by omega
  have h := base x y z
  rw [hit,RowMajor.slot_word] at h ⊢
  rw [frame _ (Or.inl (by rw [word_exact (hc.trans_le ho)]; exact hc))]
  exact h

theorem append {off : Word b} {lease ptr step X Y : ℕ} {cmd : Cmd} {ticks : ℕ}
    (he : Exec cmd s ticks t) (hL : 0 < L) (hb : L ≤ b)
    (hpack : ∀ j : Fin n, j.val/L < packets)
    (hds : packets*q ≤ ds) (hq : done+cols ≤ packets)
    (ht : addr+done*q+r*ds ≤ scratch) (ho : scratch+q ≤ off.val)
    (abi : Patch s (addr+done*q) scratch r cols ds)
    (base : StateOf enc C s hL hb addr ds done)
    (x : ∀ lane : Fin b, lane.val < L → Call.InMatrix enc s off lane X C.left)
    (y : ∀ lane : Fin b, lane.val < L → Call.InMatrix enc s off lane Y
      (MatrixTape.slice cols C.right (done*L) L lane))
    (out : Call.Product enc s t off lease X Y r C.history.length cols ptr step) :
    ∃ v, Exec (.seq cmd (afterProduct enc)) s (ticks+(2+rectCost q r cols)) v ∧
      Frame s v off.val lease addr ds r scratch q ∧
      StateOf enc C v hL hb addr ds (done+cols) := by
  obtain ⟨hptr,hstep,lo,stride,hi,hlease,hr,hc,hq',saved,hf,hout⟩ := out
  have hp := Nat.mul_le_mul_right q hq
  rw [Nat.add_mul] at hp
  have H : ResultArgs t (addr+done*q) ptr scratch r cols ds step :=
    ⟨(saved 140 (by decide) (by decide) (by decide) (by decide)).trans abi.left,hptr,
     (saved 142 (by decide) (by decide) (by decide) (by decide)).trans abi.dStride,hstep,
     (saved 144 (by decide) (by decide) (by decide) (by decide)).trans abi.rows,
     (saved 145 (by decide) (by decide) (by decide) (by decide)).trans abi.cols,
     (saved 146 (by decide) (by decide) (by decide) (by decide)).trans abi.temp,
     (saved 147 (by decide) (by decide) (by decide) (by decide)).trans abi.one⟩
  have G : Room b q (addr+done*q) ptr scratch r cols ds step :=
    ⟨by omega,by omega,by omega,hr,hc,hq',by omega,stride,Or.inl ht,Or.inr (by omega),Or.inl (by omega)⟩
  have B := baseline hpack hds (by omega) (by omega) base hf
  obtain ⟨v,hev,hframe,hB⟩ := after_kernel enc C he hL hb hpack hds hq (by omega) H G B
    (fun lane hl => hout lane _ _ (x lane hl) (y lane hl))
  refine ⟨v,hev,?_,hB⟩
  intro z hz hz' hz''
  rw [hframe z _ hz',hf z hz'']
  intro i hI
  have hrow := Nat.mul_le_mul_right ds (Nat.succ_le_of_lt hI)
  rw [Nat.succ_mul] at hrow
  omega

noncomputable def price (time α : ℝ) (q u r cols : ℕ) :=
  ⌈time*(u:ℝ)^α⌉₊ + (2+rectCost q r cols)

theorem price_mono (time α : ℝ) (q u r : ℕ) {x y : ℕ} (h : x ≤ y) :
    price time α q u r x ≤ price time α q u r y := by
  unfold price rectCost lineCost
  gcongr

def Pass (e : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop)
    (α : ℝ) (cmd : Cmd) (cw space : ℕ) (time : ℝ) : Prop :=
  ∀ N b u bank X Y r n cols : ℕ, ∀ C : Cache F r n, wordBits cw N ≤ b →
    0 < u → u ≤ N+2 → bank ≤ (N+2)^g →
    X+r*C.history.length ≤ bank → Y+C.history.length*cols ≤ bank →
    shape u r C.history.length cols →
    legalCode b (compile cmd) ∧
    ∀ (s : State b) (off : Word b) (L packets addr ds done scratch : ℕ),
      off.val ≤ (N+2)^g → ∀ (hL : 0 < L) (hb : L ≤ b),
      (∀ j : Fin n, j.val/L < packets) → packets*q ≤ ds → done+cols ≤ packets →
      addr+done*q+r*ds ≤ scratch → scratch+q ≤ off.val →
      Call.Args s off bank u X Y r C.history.length cols →
      Patch s (addr+done*q) scratch r cols ds →
      StateOf e C s hL hb addr ds done →
      (∀ lane : Fin b, lane.val < L → Call.InMatrix e s off lane X C.left) →
      (∀ lane : Fin b, lane.val < L → Call.InMatrix e s off lane Y
        (MatrixTape.slice cols C.right (done*L) L lane)) →
      ∃ t k, Exec cmd s k t ∧ RAM.run (compile cmd) (k+1) (word b 0) s = some t ∧
        k+1 ≤ price time α q u r cols ∧
        Frame s t off.val ((N+2)^space) addr ds r scratch q ∧ StateOf e C t hL hb addr ds (done+cols)

def Family (e : F ≃ Fin q) (g : ℕ) (shape : ℕ → ℕ → ℕ → ℕ → Prop) (α : ℝ) : Prop :=
  ∃ (cmd : Cmd) (cw space : ℕ) (time : ℝ), 0 < cw ∧ 0 < time ∧ High cmd ∧
    Pass e g shape α cmd cw space time

theorem ready {g : ℕ} {shape : ℕ → ℕ → ℕ → ℕ → Prop} {α : ℝ}
    (h : Call.Family enc g shape α) : Family enc g shape α := by
  obtain ⟨inner,c,space,time,hc,ht,hs,run⟩ := h
  let cmd := inner.seq (afterProduct enc)
  let cw := c+RankOne.factor q 0 (compile cmd)
  have H : High cmd := fun z hz he =>
    (Bool.and_eq_true _ _).mpr ⟨hs z hz he,patch_high enc z hz he⟩
  refine ⟨cmd,cw,space,time,by unfold cw; omega,ht,H,?_⟩
  intro N b u bank X Y r n cols C hb hu hu' hbank hx hy hshape
  obtain ⟨hLegal,_,_⟩ := RankOne.enough q 0 N (compile cmd)
  have hw : wordBits (RankOne.factor q 0 (compile cmd)) N ≤ b :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hb
  have hw' : wordBits c N ≤ b := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hb
  have legal := DriveWidth.legal_up hw hLegal
  refine ⟨legal,?_⟩
  intro s off L packets addr ds done scratch hoff hL hL' hpack hds hcols ht' ho A P B x y
  obtain ⟨t,k,ptr,step,he,_,toll,out⟩ :=
    (run N b u bank X Y r C.history.length cols hw' hu hu' hbank hx hy hshape).2 s off A hoff
  obtain ⟨v,ev,hf,hB⟩ := append he hL hL' hpack hds hcols ht' ho P B x y out
  have hspan := legal.1
  rw [compile_length] at hspan
  have hv : Exec cmd s (k+(2+rectCost q r cols)) v := ev
  refine ⟨v,_,hv,hv.run_compile (by omega),?_,hf,hB⟩
  have hticks : k+1 ≤ ⌈time*(u:ℝ)^α⌉₊ := by
    exact_mod_cast toll.trans (Nat.le_ceil _)
  unfold price
  omega


theorem accelerated (enc : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0 < η) :
    Family enc g (fun u p l w => p≤u ∧ l≤Nat.sqrt (u-1)+1 ∧ w≤u) (2+η/2) ∧
    ∃ C : ℕ, 0 < C ∧ 1/(4*(C:ℝ)) < η/4 ∧
      Family enc g (fun u p l w => p≤u ∧ l≤u ∧ w≤u^C) (1+(C:ℝ)+η/2) := by
  obtain ⟨thin,C,hC,hn,wide⟩ := Call.accelerated enc g hη
  exact ⟨ready thin,C,hC,hn,ready wide⟩

end WMI.PivotCache.PanelKernel

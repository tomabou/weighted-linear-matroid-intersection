import WMI.PivotCrossReverseBase
import WMI.PivotBankFlush
import WMI.PivotBankSave
import WMI.PivotMaybeFlush

/-! # Actual reverse-cache refresh from a saved primal bank -/
namespace WMI.PivotCache.ReverseRefresh
open WMI.RAM WMI.Packed WMI.StepTranspose WMI.Packed.Walk
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] {b q r n H g N dest tile ub : ℕ}
  {s t : State b} {e : F ≃ Fin q} {C : Cache F r n}

def PortReg (z : Reg) : Prop := z = 211 ∨ 243≤z.val ∧ z.val≤245

def Stable (z : Reg) : Prop := 63≤z.val ∧ z.val<180 ∨ 190<z.val

theorem transpose_saves (q : ℕ) (z : Reg) (h : Stable z) :
    Rows.saves z (Planes.code q)=true := by
  have hx (i : Reg) (hi : i.val < 63 ∨ ((180 : ℕ) ≤ i.val ∧ i.val ≤ 190)) : z≠i := by
    intro eq;subst i;unfold Stable at h;omega
  have S : Rows.saves z Stripe.command=true := by
    rcases h with h|h
    · exact Stripe.saves z ⟨Or.inr (by omega),hx _ (by decide)⟩
    · have g : Rows.saves z PivotCache.Gather.copy=true := by
        simp [PivotCache.Gather.copy,PivotCache.Gather.row,PivotCache.Gather.seed,
          PivotCache.Gather.line,PivotCache.Gather.body,PivotCache.Gather.next,block,Rows.saves,
          Rows.silent,hx 180 (by decide),hx 181 (by decide),hx 184 (by decide),
          hx 187 (by decide),hx 188 (by decide),hx 189 (by decide),hx 190 (by decide)]
      simp [Stripe.command,Stripe.bump,WMI.StepTranspose.Transfer.code,WMI.StepTranspose.Transfer.inArgs,WMI.StepTranspose.Transfer.tileArgs,WMI.StepTranspose.Transfer.outArgs,
        block,Rows.saves,Rows.silent,g,tile_saves z (Or.inr (by omega)),
        hx 32 (by decide),hx 33 (by decide),hx 59 (by decide),
        hx 40 (by decide),hx 41 (by decide),hx 42 (by decide),hx 43 (by decide),
        hx 180 (by decide),hx 181 (by decide),hx 182 (by decide),hx 183 (by decide),
        hx 184 (by decide),hx 185 (by decide),hx 186 (by decide)]
  have plane (m : ℕ) : Rows.saves z (Planes.plane m)=true := by
    simp [Planes.plane,Planes.before,Rect.cold,Rect.ceilSetup,Rect.code,Rect.setup,
      Grid.command,Grid.beginStripe,Grid.advanceStripe,Rows.saves,Rows.silent,block,S,
      hx 10 (by decide),hx 11 (by decide),hx 14 (by decide),hx 15 (by decide),hx 18 (by decide),
      hx 19 (by decide),hx 20 (by decide),hx 21 (by decide),hx 22 (by decide),hx 23 (by decide),
      hx 24 (by decide),hx 32 (by decide),hx 33 (by decide),hx 34 (by decide),hx 35 (by decide),
      hx 36 (by decide),hx 37 (by decide),hx 38 (by decide),hx 59 (by decide),hx 60 (by decide),
      hx 61 (by decide),hx 62 (by decide)]
  unfold Planes.code
  generalize List.finRange q = xs
  induction xs with
  | nil => rfl
  | cons a as ih => simp [Planes.each,Rows.saves,plane,ih]

structure Port (s : State b) (dest tile H : ℕ) : Prop where
  dst : s.reg 243=word b dest
  work : s.reg 244=word b tile
  depth : s.reg 245=word b H

def pin : List Op := [.mov 237 89,.mov 238 90]
def free : List Op := [.mov 89 237,.mov 90 238]
def setup (q : ℕ) : List Op :=
  [.mov 6 212,.mov 7 243,.mov 8 213,.mov 9 251,.mov 12 244,.lit 13 q,.mov 16 252,.mov 17 245]
def code (g q : ℕ) := Cmd.seq (block pin)
  (.seq (block (Bank.restore g)) (.seq (block (setup q)) (.seq (Planes.code q) (block free))))

abbrev src (g N q r n : ℕ) := Start.address (Mirror.head (Bank.raw g N) r) q r n

theorem exec (A : Port s dest tile H)
    (R : Planes.Room b q (src g N q r n) dest tile H r n)
    (M : Bank.Suspended e C s (Nat.two_pow_pos H) R.lanes g N) (head : Bank.Header s N)
    (destHigh : Bank.top (Bank.raw g N) q r n (2^H)≤dest)
    (workHigh : Bank.top (Bank.raw g N) q r n (2^H)≤tile)
    (text : (code g q).span<2^b) :
    ∃ t k, Exec (code g q) s (g+44+k) t ∧
      RAM.run (compile (code g q)) (g+45+k) (word b 0) s=some t ∧
      k≤CrossBlock.refreshCharge q r n H ∧
      Bank.Suspended e C t (Nat.two_pow_pos H) R.lanes g N ∧
      CrossBlock.BaseTranspose e C t dest (2^H) (Nat.two_pow_pos H) R.lanes ∧
      Planes.Frame s t dest tile q H r n ∧
      t.reg 89=s.reg 89 ∧ t.reg 90=s.reg 90 ∧ Bank.Controls s t ∧ t.reg 211=s.reg 211 := by
  let u := execute pin s
  have U : Bank.Suspended e C u (Nat.two_pow_pos H) R.lanes g N := M.frame (fun _ _ _=>rfl)
  obtain ⟨v,res,vm,live,regs⟩ := Bank.resume U (show Bank.Header u N from head)
  let w := execute (setup q) v
  have ports : Planes.Args w (src g N q r n) dest tile q H r n := by
    refine ⟨live.ready.packed.anchors.dest,?_,live.ready.packed.anchors.rows,live.columns,
      ?_,rfl,live.lanes,?_⟩
    · change v.reg 243=_
      exact (regs 243 (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.dst
    · change v.reg 244=_
      exact (regs 244 (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.work
    · change v.reg 245=_
      exact (regs 245 (by decide) (by decide) (by decide) (by decide) (by decide)).trans A.depth
  have wm : w.mem=s.mem := vm
  have view : PlaneFlush.StateOf e C w (Nat.two_pow_pos H) R.lanes (src g N q r n)
      (Rows.stride n q (2^H)) 0 := live.ready.packed.base
  have pc := text
  unfold code at pc
  have pc' : (Planes.code q).span<2^b := by simp [Cmd.span] at pc; omega
  obtain ⟨x,k,run,_,bill,fr,T⟩ := CrossBlock.refresh ports R view pc'
  let y := execute free x
  have same (a : Reg) (ha : a=237 ∨ a=238) : x.reg a=u.reg a := by
    rcases ha with ha|ha <;> subst a
    all_goals
      rw [Rows.saved run _ (transpose_saves q _ (by unfold Stable;decide))]
      first
        | exact regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have full : Exec (code g q) s (g+44+k) y := by
    rw [show g+44+k=2+((g+32)+(8+(k+2))) by omega]
    exact .seq (block_exec _ _) (.seq res (.seq (block_exec _ _) (.seq run (block_exec _ _))))
  refine ⟨y,k,full,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using full.run_compile text,
    bill,M.frame (fun a _ h => ?_),T,?_,?_,?_,?_,?_⟩
  · exact (fr a (Or.inl (h.trans_le destHigh)) (Or.inl (h.trans_le workHigh))).trans (congrFun wm a)
  · exact fun a h j => (fr a h j).trans (congrFun wm a)
  · change x.reg 237=s.reg 89
    exact same 237 (Or.inl rfl)
  · change x.reg 238=s.reg 90
    exact same 238 (Or.inr rfl)

  · have keep (o : Reg) (ho : Bank.Control o) : Stable o := by
      simp only [Bank.Control,List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with h|h|h|h|h|h|h|h|h|h|h <;> subst o <;> (unfold Stable; decide)
    have keep_setup (o : Reg) (ho : Stable o) : Rows.saves o (block (setup q))=true := by
      have ne (a : Reg) (ha : a.val<63) : o≠a := by intro eq;subst o;unfold Stable at ho;omega
      simp [setup,block,Rows.saves,Rows.silent,ne 6 (by decide),ne 7 (by decide),
        ne 8 (by decide),ne 9 (by decide),ne 12 (by decide),ne 13 (by decide),ne 16 (by decide),
        ne 17 (by decide)]
    intro o ho
    have ne (a : Reg) (ha : a=89 ∨ a=90 ∨ a=237 ∨ a=238) : o≠a := by
      intro he;subst a
      rcases ha with h|h|h|h <;> subst o <;> exact (by decide : ¬Bank.Control _) ho
    have frPin : Rows.saves o (block pin)=true := by
      simp [pin,block,Rows.saves,Rows.silent,ne 237 (by decide),ne 238 (by decide)]
    have frFree : Rows.saves o (block free)=true := by
      simp [free,block,Rows.saves,Rows.silent,ne 89 (by decide),ne 90 (by decide)]
    exact (Rows.saved (block_exec free x) _ frFree).trans
      ((Rows.saved run _ (transpose_saves q _ (keep _ ho))).trans
        ((Rows.saved (block_exec (setup q) v) _ (keep_setup _ (keep _ ho))).trans
          ((Bank.controls_resume regs _ ho).trans (Rows.saved (block_exec pin s) _ frPin))))

  · change x.reg 211=s.reg 211
    rw [Rows.saved run 211 (transpose_saves q 211 (by unfold Stable;decide))]
    change v.reg 211=s.reg 211
    rw [regs 211 (by decide) (by decide) (by decide) (by decide) (by decide)]
    rfl

private theorem saves_append (z : Reg) (a d : List Op) :
    Rows.saves z (block (a++d))=(Rows.saves z (block a) && Rows.saves z (block d)) := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [block,Rows.saves,ih,Bool.and_assoc]

private theorem restore_high (g : ℕ) (z : Reg)
    (h : PortReg z) : Rows.saves z (block (Bank.restore g))=true := by
  have ne (a : Reg) (ha : a.val<211 ∨ (211<a.val ∧ a.val<243) ∨ 245<a.val) : z≠a := by
    intro eq;subst z
    rcases h with eq|h
    · subst a; omega
    · omega
  have hpos : Rows.saves z (block (Bank.position g))=true := by
    have h' := Bank.save_saves g z (ne 89 (by decide)) (ne 90 (by decide))
      (ne 185 (by decide)) (ne 203 (by decide))
    rw [Bank.save,saves_append,Bool.and_eq_true] at h'
    exact h'.1
  have hf : ∀ xs : List Reg, (∀ a∈xs, z≠a) → Rows.saves z (block (Bank.fill xs))=true := by
    intro xs h'
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp [Bank.fill,block,Rows.saves,Rows.silent,h' a List.mem_cons_self,
        ne 90 (by decide),ih (fun a ha=>h' a (List.mem_cons_of_mem _ ha))]
  rw [Bank.restore,saves_append,hpos]
  apply hf
  intro a ha
  simp only [Bank.regs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha|ha <;> subst a <;> exact ne _ (by decide)

theorem flush_port {inner : Cmd} (save : FlushBoot.Keeps inner)
    (x : Reg) (hx : PortReg x) : Rows.saves x (Bank.flush inner g)=true := by
  have hs : x.val=211 ∨ 243≤x.val ∧ x.val≤245 := by
    rcases hx with h|h
    · subst x; exact Or.inl rfl
    · exact Or.inr h
  have ne (r : Reg) (h : r.val<211 ∨ 211<r.val ∧ r.val<243) : x≠r := by intro eq;subst x;omega
  have hi := save x (by unfold FlushBoot.registers; refine ⟨by omega,ne 220 (by decide),
    ne 221 (by decide),?_⟩;intro eq;subst x;omega)
  have saveB := Bank.save_saves g x (ne 89 (by decide)) (ne 90 (by decide))
    (ne 185 (by decide)) (ne 203 (by decide))
  have sp : Rows.saves x (block Bank.spill)=true := by
    simp [Bank.spill,Bank.spillSlots,block,Rows.saves,Rows.silent,
      ne 223 (by decide),ne 224 (by decide),ne 225 (by decide),ne 226 (by decide),
      ne 227 (by decide),ne 228 (by decide),ne 229 (by decide),ne 230 (by decide),
      ne 231 (by decide),ne 232 (by decide),ne 233 (by decide)]
  have rc : Rows.saves x (block Bank.recover)=true := by
    simp [Bank.recover,Bank.spillSlots,block,Rows.saves,Rows.silent,
      ne 100 (by decide),ne 101 (by decide),ne 102 (by decide),ne 103 (by decide),
      ne 104 (by decide),ne 141 (by decide),ne 163 (by decide),ne 165 (by decide),
      ne 170 (by decide),ne 178 (by decide),ne 179 (by decide)]
  simp [Bank.flush,Rows.saves,restore_high g x hx,sp,hi,rc,saveB]

def refill (inner : Cmd) (g q : ℕ) := Cmd.seq (Bank.flush inner g) (code g q)

/-- The transpose refresh is on the same charged trace as the primal
flush, not an interpretation change between two already prepared states. -/
theorem refill_exec {inner : Cmd} {grid cw lease : ℕ} {η D : ℝ}
    (save : FlushBoot.Keeps inner) (pass : FlushBoot.Pass e grid η inner cw lease D)
    (A : Port s dest tile H)
    (R : Planes.Room b q (src g N q r n) dest tile H r n)
    (M : Bank.Suspended e C s (Nat.two_pow_pos H) R.lanes g N) (head : Bank.Header s N)
    (hw : Contract.wordBits cw N≤b) (hr : 0<r) (hrn : r≤n) (hrN : r≤N+1) (hn : n≤(N+2)^grid)
    (hk : C.history.length≤Cost.blockSize r) (hl : 2^H≤logUnit n)
    (hoff : Bank.top (Bank.raw g N) q r n (2^H)≤(N+2)^grid) (headLeft : 1<Bank.ptr g N)
    (destHigh : Bank.top (Bank.raw g N) q r n (2^H)≤dest)
    (workHigh : Bank.top (Bank.raw g N) q r n (2^H)≤tile)
    (text : (refill inner g q).span<2^b) :
    ∃ t k f, Exec (refill inner g q) s (Bank.flushBill g k+(g+44+f)) t ∧
      RAM.run (compile (refill inner g q)) (Bank.flushBill g k+(g+44+f)+1) (word b 0) s=some t ∧
      ((k+1:ℕ):ℝ)≤D*n*(r:ℝ)^(1+η)/(2^H:ℕ) ∧ f≤CrossBlock.refreshCharge q r n H ∧
      Bank.Suspended e C.flush t (Nat.two_pow_pos H) R.lanes g N ∧
      CrossBlock.BaseTranspose e C.flush t dest (2^H) (Nat.two_pow_pos H) R.lanes ∧
      ReverseU.Image e C.flush t ub (2^H) (Nat.two_pow_pos H) R.lanes ∧
      Bank.Controls s t ∧ t.reg 211=s.reg 211 ∧
      (∀ a : Word b, (a.val<Bank.ptr g N ∨
        Bank.top (Bank.raw g N) q r n (2^H)+(N+2)^lease≤a.val) →
        (a.val<dest ∨ Planes.endDst dest q H r n≤a.val) →
        (a.val<tile ∨ tile+2^H≤a.val) → t.mem a=s.mem a) := by
  obtain ⟨v,k,ex,hBill,live,frame,headV,keep⟩ :=
    Bank.flush_exec save pass M head hw hr hrn hrN hn hk hl hoff headLeft
  have V : Port v dest tile H :=
    ⟨(Rows.saved ex _ (flush_port save _ (by unfold PortReg;decide))).trans A.dst,
      (Rows.saved ex _ (flush_port save _ (by unfold PortReg;decide))).trans A.work,
      (Rows.saved ex _ (flush_port save _ (by unfold PortReg;decide))).trans A.depth⟩
  have pc := text
  simp only [refill,Cmd.span] at pc
  obtain ⟨t,f,rf,_,price,filled,B,newFrame,_,_,keep',ptrT⟩ :=
    exec V R live headV destHigh workHigh (by omega)
  have final : Exec (refill inner g q) s (Bank.flushBill g k+(g+44+f)) t := .seq ex rf
  exact ⟨t,k,f,final,final.run_compile text,by exact_mod_cast hBill,price,filled,B,
    ReverseU.empty t ub _ _,(fun a ha => (keep' a ha).trans (keep a ha)),
    ptrT.trans (Rows.saved ex 211 (flush_port save _ (by unfold PortReg;decide))),
    fun a h₀ h₁ h₂ => (newFrame a h₁ h₂).trans (frame a h₀)⟩

theorem probe_ports (g : ℕ) (x : Reg) (hx : PortReg x) :
    Rows.saves x (Bank.fullProbe g)=true := by
  have hs : x.val=211 ∨ 243≤x.val ∧ x.val≤245 := by
    rcases hx with h|h
    · subst x; exact Or.inl rfl
    · exact Or.inr h
  have ne (r : Reg) (h : r.val<211 ∨ 211<r.val ∧ r.val<243) : x≠r := by intro eq;subst x;omega
  have hp : Rows.saves x (block (Bank.position g))=true := by
    have ht := Bank.save_saves g x (ne 89 (by decide)) (ne 90 (by decide))
      (ne 185 (by decide)) (ne 203 (by decide))
    rw [Bank.save,saves_append,Bool.and_eq_true] at ht
    exact ht.1
  have hl : Rows.saves x Bank.limitCode=true := Bank.limit_saves _ (by omega)
  simp [Bank.fullProbe,Bank.fetchCount,Bank.testFull,block,Rows.saves,Rows.silent,hp,hl,
    ne 230 (by decide),ne 231 (by decide),ne 234 (by decide)]

def maybeRefill (inner : Cmd) (g q : ℕ) : Cmd :=
  .seq (Bank.fullProbe g) (.branch 230 (refill inner g q) .skip)

theorem maybeRefill_exec {inner : Cmd} {grid cw lease : ℕ} {η D : ℝ}
    (save : FlushBoot.Keeps inner) (pass : FlushBoot.Pass e grid η inner cw lease D)
    (A : Port s dest tile H)
    (R : Planes.Room b q (src g N q r n) dest tile H r n)
    (M : Bank.Suspended e C s (Nat.two_pow_pos H) R.lanes g N) (head : Bank.Header s N)
    (hw : Contract.wordBits cw N≤b) (hr : 0<r) (hrn : r≤n) (hrN : r≤N+1) (hn : n≤(N+2)^grid)
    (hk : C.history.length≤Cost.blockSize r) (hl : 2^H≤logUnit n)
    (hoff : Bank.top (Bank.raw g N) q r n (2^H)≤(N+2)^grid) (headLeft : 1<Bank.ptr g N)
    (destHigh : Bank.top (Bank.raw g N) q r n (2^H)≤dest)
    (workHigh : Bank.top (Bank.raw g N) q r n (2^H)≤tile)
    (B : CrossBlock.BaseTranspose e C s dest (2^H) (Nat.two_pow_pos H) R.lanes)
    (U : ReverseU.Image e C s ub (2^H) (Nat.two_pow_pos H) R.lanes)
    (text : (maybeRefill inner g q).span<2^b) :
    ∃ t k, Exec (maybeRefill inner g q) s k t ∧
      RAM.run (compile (maybeRefill inner g q)) (k+1) (word b 0) s=some t ∧
      Bank.Suspended e (Bank.afterLimit C) t (Nat.two_pow_pos H) R.lanes g N ∧
      CrossBlock.BaseTranspose e (Bank.afterLimit C) t dest (2^H) (Nat.two_pow_pos H) R.lanes ∧
      ReverseU.Image e (Bank.afterLimit C) t ub (2^H) (Nat.two_pow_pos H) R.lanes ∧
      (Bank.afterLimit C).history.length<Cost.blockSize r ∧ (Bank.afterLimit C).eval=C.eval ∧
      Bank.Controls s t ∧ t.reg 211=s.reg 211 ∧
      (∀ a : Word b, (a.val<Bank.ptr g N ∨
        Bank.top (Bank.raw g N) q r n (2^H)+(N+2)^lease≤a.val) →
        (a.val<dest ∨ Planes.endDst dest q H r n≤a.val) →
        (a.val<tile ∨ tile+2^H≤a.val) → t.mem a=s.mem a) ∧
      ((C.history.length<Cost.blockSize r ∧ k=Bank.probeBill g r+1 ∧ t.mem=s.mem) ∨
        (C.history.length=Cost.blockSize r ∧ ∃ f p,
          k=Bank.probeBill g r+(1+(Bank.flushBill g f+(g+44+p))+1) ∧
          ((f+1:ℕ):ℝ)≤D*n*(r:ℝ)^(1+η)/(2^H:ℕ) ∧ p≤CrossBlock.refreshCharge q r n H)) := by
  obtain ⟨v,probe,vm,flag,keep⟩ := Bank.full_probe M head hr
  have headV : Bank.Header v N := by unfold Bank.Header at *;rw [vm];exact head
  have P : Port v dest tile H :=
    ⟨(Rows.saved probe _ (probe_ports _ _ (by unfold PortReg;decide))).trans A.dst,
      (Rows.saved probe _ (probe_ports _ _ (by unfold PortReg;decide))).trans A.work,
      (Rows.saved probe _ (probe_ports _ _ (by unfold PortReg;decide))).trans A.depth⟩
  have mv := M.frame (fun a _ _ => congrFun vm a)
  have stablePtr := Rows.saved probe 211 (probe_ports g _ (by unfold PortReg;decide))
  have fit : 1<2^b := by have := Nat.lt_two_pow_self (n:=b); have := Nat.two_pow_pos H; have := R.lanes; omega
  by_cases full : C.history.length=Cost.blockSize r
  · have fire : v.reg 230 ≠ word b 0 := by
      rw [flag,ite_eq_left full]
      exact wNonzero fit (by decide)
    have pc := text
    simp only [maybeRefill,Cmd.span] at pc
    obtain ⟨t,f,p,run,_,fb,pb,ready,B',U',control,ptrT,frame⟩ :=
      refill_exec save pass P R mv headV hw hr hrn hrN hn hk hl hoff headLeft destHigh workHigh (by omega)
    have final : Exec (maybeRefill inner g q) s
        (Bank.probeBill g r+(1+(Bank.flushBill g f+(g+44+p))+1)) t :=
      .seq probe (.yes fire run)
    have CF : Bank.afterLimit C=C.flush := by simp [Bank.afterLimit,full]
    exact ⟨t,_,final,final.run_compile text,CF.symm ▸ ready,CF.symm ▸ B',CF.symm ▸ U',
      Bank.afterLimit_length hk,Bank.afterLimit_eval,fun z hz => (control z hz).trans (keep z hz),
      ptrT.trans stablePtr,
      (fun a h₀ h₁ h₂ => (frame a h₀ h₁ h₂).trans (congrFun vm a)),
      Or.inr ⟨full,f,p,rfl,fb,pb⟩⟩
  · have fire : v.reg 230=word b 0 := by rw [flag,ite_eq_right full]
    have final : Exec (maybeRefill inner g q) s (Bank.probeBill g r+1) v := .seq probe (.no fire .skip)
    have CF : Bank.afterLimit C=C := by simp [Bank.afterLimit,full]
    have vb : CrossBlock.BaseTranspose e C v dest (2^H) (Nat.two_pow_pos H) R.lanes := by
      intro i j x;unfold hit;rw [vm];exact B i j x
    have vu : ReverseU.Image e C v ub (2^H) (Nat.two_pow_pos H) R.lanes := by
      intro j i x;unfold hit;rw [vm];exact U j i x
    exact ⟨v,_,final,final.run_compile text,CF.symm ▸ mv,CF.symm ▸ vb,CF.symm ▸ vu,
      Bank.afterLimit_length hk,Bank.afterLimit_eval,keep,stablePtr,
      (fun a _ _ _ => congrFun vm a),Or.inl ⟨by omega,rfl,vm⟩⟩

end WMI.PivotCache.ReverseRefresh

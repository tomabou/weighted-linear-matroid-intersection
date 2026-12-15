import WMI.PivotFlushCost

/-!
# Reusable resident flush with a software calling convention

The persistent registers describe three physical rectangles (the two
factor arrays and the mutable baseline), one q-word temporary packet,
and the start of the leased work area. The active count is in r85.
The short prelude derives the runtime loop arguments. On return the
same resident image represents the newly flushed cache.
-/
namespace WMI.PivotCache.FlushBoot
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.PivotCache.PlaneFlush
open WMI.PivotCache.PanelHeader

variable {F : Type} [Field F] {b q r n k lanes : ℕ} {e : F ≃ Fin q} {C : Cache F r n}
  {s t : State b} {hL : 0 < lanes} {hb : lanes ≤ b}

structure Geometry (b : ℕ) where
  offset : Word b
  pL : ℕ
  sL : ℕ
  pR : ℕ
  sR : ℕ
  addr : ℕ
  ds : ℕ
  scratch : ℕ

variable {G : Geometry b}

structure Anchors (s : State b) (G : Geometry b) (r packets : ℕ) : Prop where
  offset : s.reg 255 = G.offset
  left : s.reg 216 = word b G.pL
  left_stride : s.reg 217 = word b G.sL
  right : s.reg 218 = word b G.pR
  right_stride : s.reg 219 = word b G.sR
  dest : s.reg 212 = word b G.addr
  rows : s.reg 213 = word b r
  scratch : s.reg 214 = word b G.scratch
  dst_stride : s.reg 215 = word b G.ds
  count : s.reg 222 = word b packets

structure Resident (e : F ≃ Fin q) (C : Cache F r n) (s : State b)
    (hL : 0 < lanes) (hb : lanes ≤ b) (G : Geometry b) : Prop where
  anchors : Anchors s G r (Rows.parts n lanes)
  active : s.reg 85 = word b C.history.length
  room : PanelCallback.Room q r C.history.length (Rows.parts n lanes)
    G.pL G.sL G.pR G.sR G.addr G.ds G.scratch G.offset.val
  base : StateOf e C s hL hb G.addr G.ds 0
  factors : PanelCallback.Source e C s lanes (Rows.parts n lanes) G.pL G.sL G.pR G.sR

def registers (z : Reg) : Prop := 211 ≤ z.val ∧ z ≠ 220 ∧ z ≠ 221 ∧ z ≠ 254

def Keeps (cmd : Cmd) : Prop := ∀ z : Reg, registers z → Rows.saves z cmd = true

theorem Anchors.frame {packets : ℕ} {cmd : Cmd} {a : ℕ} (H : Anchors s G r packets)
    (he : Exec cmd s a t) (save : Keeps cmd) : Anchors t G r packets := by
  constructor
  all_goals
    rw [Rows.saved he _ (save _ (by unfold registers; decide))]
    first | exact H.offset | exact H.left | exact H.left_stride | exact H.right |
      exact H.right_stride | exact H.dest | exact H.rows | exact H.scratch |
      exact H.dst_stride | exact H.count

theorem Resident.reset {cmd : Cmd} {a : ℕ} (H : Resident e C s hL hb G)
    (he : Exec cmd s a t) (save : Keeps cmd) (hz : t.reg 85 = word b 0)
    (B : StateOf e C.flush t hL hb G.addr G.ds 0) : Resident e C.flush t hL hb G := by
  refine ⟨H.anchors.frame he save,by simpa using hz,?_,B,?_⟩
  · have R := H.room
    exact ⟨R.rows,by simp,R.rightStride,R.dstStride,R.leftFit,
      by simpa using (Nat.le_add_right _ _).trans R.rightFit,R.dstFit,R.scratchFit⟩
  · constructor
    · intro _ j
      exact Fin.elim0 (Fin.cast C.flush_length j)
    · intro i
      exact Fin.elim0 (Fin.cast C.flush_length i)

def prepare : List Op :=
  [.mov 206 222,.mov 207 213,.lit 220 1,.alu .add 220 213 220,.mov 221 85]

def code (inner : Cmd) := Cmd.seq (block prepare) inner

theorem saves {inner : Cmd} (H : PackedFlush.High inner) : Keeps (code inner) := by
  intro z h
  obtain ⟨hz,h₁,h₂,h₃⟩ := h
  have hn (a : Reg) (ha : a.val < 211) : z ≠ a := by intro e; subst a; omega
  simp [code,prepare,Rows.saves,Rows.silent,block,H z hz h₃,h₁,h₂,hn 206 (by decide),hn 207 (by decide)]

theorem init (H : Resident e C s hL hb G) :
    let t := execute prepare s
    Exec (block prepare) s 5 t ∧
    Persistent t G.offset G.pL G.sL G.pR G.sR (r+1) C.history.length G.addr r G.scratch G.ds ∧
    t.reg 206 = word b (Rows.parts n lanes) ∧ t.reg 207 = word b r ∧ t.mem = s.mem := by
  intro t
  have A := H.anchors
  refine ⟨block_exec _ _,⟨A.offset,A.left,A.left_stride,A.right,A.right_stride,?_,H.active,
    A.dest,A.rows,A.scratch,A.dst_stride⟩,A.count,A.rows,rfl⟩
  change Bin.eval .add (s.reg 213) (word b 1) = _
  rw [A.rows,Walk.wAdd]

def Pass (e : F ≃ Fin q) (g : ℕ) (η : ℝ) (cmd : Cmd) (cw space : ℕ) (D : ℝ) : Prop :=
  ∀ N b r n lanes : ℕ, ∀ C : Cache F r n, wordBits cw N ≤ b →
    0 < r → r ≤ n → r ≤ N+1 → n ≤ (N+2)^g → C.history.length ≤ blockSize r →
    ∀ (hL : 0 < lanes) (hb : lanes ≤ b), lanes ≤ logUnit n →
    legalCode b (compile cmd) ∧
    ∀ (s : State b) (G : Geometry b), G.offset.val ≤ (N+2)^g → Resident e C s hL hb G →
      ∃ t ticks, Exec cmd s ticks t ∧ RAM.run (compile cmd) (ticks+1) (word b 0) s = some t ∧
        ((ticks+1:ℕ):ℝ) ≤ D*n*(r:ℝ)^(1+η)/lanes ∧
        PanelKernel.Frame s t G.offset.val ((N+2)^space) G.addr G.ds r G.scratch q ∧
        Resident e C.flush t hL hb G

theorem charged (enc : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (cmd : Cmd) (cw space : ℕ) (D : ℝ), 0 < cw ∧ 0 < D ∧ Keeps cmd ∧
      Pass enc g η cmd cw space D := by
  obtain ⟨inner,c,space,D,hc,hD,hHigh,run⟩ := FlushCost.charged enc g hη
  let cmd := code inner
  let cw := c+RankOne.factor q 0 (compile cmd)
  have stable : Keeps cmd := saves hHigh
  refine ⟨cmd,cw,space,D+20,by unfold cw; omega,by positivity,stable,?_⟩
  intro N b r n lanes C hw hr hrn hrN hn hk hL hb hl
  obtain ⟨hLegal,_,_⟩ := RankOne.enough q 0 N (compile cmd)
  have hw' : wordBits (RankOne.factor q 0 (compile cmd)) N ≤ b :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hw
  have hwc : wordBits c N ≤ b := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hw
  have legal := DriveWidth.legal_up hw' hLegal
  refine ⟨legal,?_⟩
  intro s G hoff H
  let v := execute prepare s
  obtain ⟨ep,H',hsize,hwidth,hm⟩ := init H
  have base : StateOf enc C v hL hb G.addr G.ds 0 := H.base
  have source : PanelCallback.Source enc C v lanes (Rows.parts n lanes) G.pL G.sL G.pR G.sR :=
    ⟨H.factors.left,H.factors.right⟩
  obtain ⟨t,ticks,ex,_,charge,frame,hz,out⟩ :=
    (run N b r n lanes C hwc hr hrn hrN hn hk hL hb hl).2 v G.offset G.pL G.sL G.pR G.sR
      G.addr G.ds G.scratch hoff H.room H' hsize hwidth base source
  have he : Exec cmd s (5+ticks) t := .seq ep ex
  have hspan := legal.1
  rw [compile_length] at hspan
  refine ⟨t,_,he,he.run_compile (by omega),?_,?_,H.reset he stable hz out⟩
  · have hlanes : (lanes:ℝ) ≤ 4*n := by
      have := Nat.log2_le_self (n+2)
      unfold logUnit at hl
      exact_mod_cast (show lanes ≤ 4*n by omega)
    have hr' := Real.one_le_rpow (by exact_mod_cast hr : (1:ℝ) ≤ r)
      (by positivity : 0 ≤ 1+η)
    have hl' : (0:ℝ) < lanes := by exact_mod_cast hL
    rw [le_div_iff₀ hl'] at charge ⊢
    push_cast at charge ⊢
    linarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α:=ℝ) n)]
  · intro x hx hx' hx''
    exact (frame x hx hx' hx'').trans (congrFun hm x)

end WMI.PivotCache.FlushBoot

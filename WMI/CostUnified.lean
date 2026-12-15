import WMI.CostAspectGate
import WMI.CostWideLocated

/-!
# Common-width execution for composed aspect branches

Both branches can use the same word width selected for the final,
fixed guarded program. Their kernel contracts remain explicit. This
file does not prove that any particular full/scale/profile commands
satisfy those contracts. The reduced scale starts at the actual
r191/r192 profile and gathered-column addresses, not at an unspecified
array elsewhere in memory.
-/
namespace WMI.Cost.Unified
open WMI.RAM WMI.Contract WMI.Cold
open WMI.Cost.Trace WMI.Cost.Aspect WMI.Cost.Wide
noncomputable section

variable {F : Type} [Field F] {r n d b Q : ℕ} {a : Problem F r n}
variable {e : F → Fin Q} {η lanes τ budget : ℝ}

theorem full_exec (ha : a.admissible d) {solve : Cmd}
    (K : Outer.Kernel e ha b solve η lanes τ)
    (hbase : scratch r n+(n+2)^(d+6) < 2^b) (value : ∀ v∈inputWords e a, v < 2^b)
    (hQ : Q ≤ 2^b) :
    ∃ (t : State b) (k : ℕ) (c : Chain a d (lengthBits r n d) (Trace.start ha)),
      Exec (Outer.code d solve) (Contract.initial (inputWords e a)) k t ∧
      output b r n t c.answer ∧ a.correct c.answer ∧
      (k:ℝ) ≤ (Outer.extra r n d:ℝ) + τ*c.bill η lanes := by
  have hs : scratch r n < 2^b := (Nat.le_add_right _ _).trans_lt hbase
  have cap := First.capacity ha.1 ha.2.1 ha.2.2.1 hbase value
  obtain ⟨u,hu,raw⟩ := Boot.execution e ha.1 ha.2.1 ha.2.2.1 hbase value
  obtain ⟨v,hv,hi,hm⟩ := Counter.execution raw ha.1 cap
  have ready := K.first (Boot.image ha raw hs hQ) hv hi hm
  obtain ⟨w,k,R,hw,hc,hp,hq',hk⟩ := K.executeScale ready hi
  obtain ⟨z,l,c,hz,done,hl⟩ := Outer.iterate K hp hq' hc
  obtain ⟨t,ht,out,correct⟩ := Decode.chain ha c done
  have he := Exec.seq hu (Exec.seq hv (Exec.seq hw (Exec.seq hz ht)))
  refine ⟨t,_,.more R c,he,out,correct,?_⟩
  have hbc : 1 ≤ Boot.clocks r n d := by unfold Boot.clocks;omega
  have hdc : 1 ≤ Decode.clocks r := by unfold Decode.clocks;omega
  change _ ≤ (Outer.extra r n d:ℝ) + τ*(ledger R.buffers ((r:ℝ)^η/lanes) + c.bill η lanes)
  unfold Outer.extra
  push_cast [Nat.cast_sub hbc,Nat.cast_sub hdc]
  linarith

theorem wide_exec (ha : a.admissible d) {profile scale : Cmd}
    (prod : WideOuter.Producer e a d b profile budget) (K : WideOuter.Located.Kernel e ha b scale η τ)
    (hbase : scratch r n+(n+2)^(d+6) < 2^b) (value : ∀ v∈inputWords e a, v < 2^b) :
    ∃ (t : State b) (steps : ℕ) (keep : Finset (Fin n))
      (c : Wide.Chain a keep d (lengthBits r n d) (seed keep ha)),
      Exec (WideOuter.code d profile scale) (Contract.initial (inputWords e a)) steps t ∧
      output b r n t c.answer ∧ a.correct c.answer ∧ keep.card ≤ r^2 ∧
      (steps:ℝ) ≤ budget + (WideOuter.extra r n d keep.card:ℝ) + τ*c.bill η := by
  have hs : scratch r n < 2^b := (Nat.le_add_right _ _).trans_lt hbase
  have hn : n < 2^b := by unfold scratch right left at hs;omega
  have cap := First.capacity ha.1 ha.2.1 ha.2.2.1 hbase value
  obtain ⟨v,hv,hp⟩ := Prepare.full_run e a d cap.prepare
  obtain ⟨w,k,keep,P,G,lab,hw,hkt,hk,hprofile,hroom⟩ := prod hp
  obtain ⟨x,hx,img,_⟩ := WideImage.gather ha hbase hp hroom
  obtain ⟨y,hy,hi,hm⟩ := WideOuter.count img cap ha.1
  have hready := K.start (WideOuter.Located.handoff hroom hk hx img hy hm) hi
  obtain ⟨z,l,c,hz,hr,hl⟩ := WideOuter.Located.loop_exec K hready hi
  obtain ⟨P',S,hinput,hrm⟩ := K.finish hr
  obtain ⟨t,ht,hfinal⟩ := LiftOutput.execution hinput hrm hn
  rw [WideImage.decode] at hfinal
  have hcost : 1 ≤ LiftOutput.clocks r := by unfold LiftOutput.clocks;omega
  have he := Exec.seq hv (Exec.seq hw (Exec.seq hx (Exec.seq hy (Exec.seq hz ht))))
  refine ⟨t,_,keep,c,he,hfinal,c.correct ha hprofile,hk,?_⟩
  unfold WideOuter.extra
  push_cast [Nat.cast_sub hcost]
  linarith

def code (d q : ℕ) (solve profile scale : Cmd) :=
  AspectGate.dispatch q (Outer.code d solve) (WideOuter.code d profile scale)

def workExp (d q spare : ℕ) : ℕ := max (d+6+spare) (3*(q+4))

def wordFactor (Q d q spare : ℕ) (solve profile scale : Cmd) :=
  factor (compile (code d q solve profile scale)) Q d (workExp d q spare)

theorem overhead (r n q p : ℕ) (hr : 0<r) (hn : r≤n) (hη : 0≤η) :
    (AspectGate.clocks n q:ℝ)+259 ≤
      (300+3*((q:ℝ)+4))*L r^(p+1)*branch n r (p+1) (q+4) η := by
  have hlog := Nat.log2_le_self n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hr.trans_le hn
  have hlog' : (n.log2:ℝ) ≤ n := by exact_mod_cast hlog
  have hB : (n:ℝ) ≤ branch n r (p+1) (q+4) η := Summary.Record.branch_ge _ _ hr hη
  have h := le_mul_of_one_le_left (le_trans (by positivity) hB) (one_le_pow₀ (L_ge r) (n:=p+1))
  have hz := mul_le_mul_of_nonneg_left (hB.trans h) (by positivity : 0≤(300+3*((q:ℝ)+4)))
  have hm := mul_le_mul_of_nonneg_left hn' (by positivity : 0≤3*((q:ℝ)+4))
  unfold AspectGate.clocks
  push_cast
  linarith

/-- The remaining interfaces are per-mode *local* contracts. Once they
are genuinely instantiated by fixed executable commands, the final
term below supplies Contract.EpsilonUniform without any additional
trace, word-length, output-lift or cost claims. -/
def Conditions (e : F ≃ Fin Q) (d p q M B spare : ℕ) (η : ℝ)
    (solve profile scale : Cmd) : Prop :=
  ∀ (r n : ℕ) (a : Problem F r n) (ha : a.admissible d),
    let b := wordBits (wordFactor Q d q spare solve profile scale) n
    (Full.Mode n r q →
      Nonempty (Outer.Kernel e ha b solve η (Full.lanes n r q) ((M:ℝ)*L r^p))) ∧
    (WideFull.Mode n r q →
      WideOuter.Producer e a d b profile ((B:ℝ)*L r^(p+1)*branch n r (p+1) (q+4) η) ∧
      Nonempty (WideOuter.Located.Kernel e ha b scale η ((M:ℝ)*L r^p)))

theorem conditional_wordRAM (e : F ≃ Fin Q) (hη : 0≤η) (hη' : η ≤ 1/2)
    {ε : ℝ} (hε : 2*η<ε) (d p q M B spare : ℕ) (solve profile scale : Cmd)
    (h : Conditions e d p q M B spare η solve profile scale) :
    EpsilonUniform e d ε := by
  let c := code d q solve profile scale
  let program := compile c
  let cf := wordFactor Q d q spare solve profile scale
  let A := (300+3*((q:ℝ)+4)) + (300+1200*(M:ℝ))*((d:ℝ)+3)+B
  obtain ⟨D,hD,hbound⟩ := all_aspects (p+1) (q+4) hη hε A (by unfold A; positivity)
  obtain ⟨C,hC⟩ := exists_nat_gt D
  refine ⟨program,cf,C,factor_pos _ _ _ _,by exact_mod_cast hD.trans hC,?_⟩
  intro r n a ha b data
  have hr := ha.1
  have hn := ha.2.1
  have hv := ha.2.2.1
  obtain ⟨legal,len,space,value,hQ⟩ := uniform e a program d (workExp d q spare) hn hv
  have hspan : c.span < 2^b := by
    have hl := legal.1
    change (compile c).length < 2^b at hl
    rw [compile_length] at hl
    exact Nat.lt_of_succ_lt hl
  have hs : scratch r n < 2^b := (Nat.le_add_right _ _).trans_lt space
  have hdexp : d+6 ≤ workExp d q spare := (Nat.le_add_right _ _).trans (Nat.le_max_left _ _)
  have hbase : scratch r n+(n+2)^(d+6) < 2^b :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hdexp) _) space
  have hdata : data.length ≤ 2^b := (len ▸ hs).le
  have hpp : (n+2)^(3*(q+4)) < 2^b :=
    ((Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)).trans (Nat.le_add_left _ _)).trans_lt space
  have hpow : r^(3*(q+4)) < 2^b := (Nat.pow_le_pow_left (by omega) _).trans_lt hpp
  have hlog : n.log2*n.log2 < 2^b := by
    have h₁ : n.log2*n.log2 ≤ n^2 := by
      simpa only [pow_two] using Nat.mul_le_mul (Nat.log2_le_self n) (Nat.log2_le_self n)
    have h₂ := Nat.pow_le_pow_left (by omega : n ≤ n+2) 2
    exact (h₁.trans (h₂.trans (Nat.pow_le_pow_right (by omega) (by omega)))).trans_lt hpp
  have hb := (First.capacity hr hn hv hbase value).prepare.bits
  let E := L r^(p+1)*branch n r (p+1) (q+4) η
  let T := ((300+1200*(M:ℝ))*((d:ℝ)+3)+B)*E
  have hBr : (n:ℝ) ≤ branch n r (p+1) (q+4) η := Summary.Record.branch_ge _ _ hr hη
  have hE : 0≤E := mul_nonneg (by have := L_pos r; positivity) (le_trans (by positivity) hBr)
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hcostFull (mode : Full.Mode n r q) :
      ∃ t k ans, Exec (Outer.code d solve) (initial (b:=b) data) k t ∧
      output b r n t ans ∧ a.correct ans ∧ (k:ℝ) ≤ T := by
    obtain ⟨K⟩ := (h r n a ha).1 mode
    obtain ⟨t,k,c,h₁,h₂,h₃,h₄⟩ := full_exec ha K hbase value hQ.le
    have hf := Full.extra hr hn mode hη p d
    have hbill := mul_le_mul_of_nonneg_left (Full.bill ha mode hη hη' p c) hM
    have hf' : (Outer.extra r n d:ℝ) ≤ 300*((d:ℝ)+3)*E := by
      simpa only [E,mul_assoc] using hf
    have hg' : (M:ℝ)*(L r^p*c.bill η (Full.lanes n r q)) ≤ 1200*(M:ℝ)*((d:ℝ)+3)*E := by
      convert hbill using 1
      unfold E
      ring
    have he' : 0 ≤ (B:ℝ)*E := mul_nonneg hB hE
    refine ⟨t,k,c.answer,h₁,h₂,h₃,h₄.trans ?_⟩
    unfold T
    linarith [show ((M:ℝ)*L r^p)*c.bill η (Full.lanes n r q) =
      (M:ℝ)*(L r^p*c.bill η (Full.lanes n r q)) by ring]
  have hcostWide (mode : WideFull.Mode n r q) :
      ∃ t k ans, Exec (WideOuter.code d profile scale) (initial (b:=b) data) k t ∧
      output b r n t ans ∧ a.correct ans ∧ (k:ℝ) ≤ T := by
    obtain ⟨prod,⟨K⟩⟩ := (h r n a ha).2 mode
    obtain ⟨t,k,s,c,h₁,h₂,h₃,hcard,h₄⟩ := wide_exec ha prod K hbase value
    have hf := WideFull.base mode hr hn hcard p d hη
    have hbill := mul_le_mul_of_nonneg_left (WideFull.bill ha mode hcard c hη' p) hM
    have hf' : (WideOuter.extra r n d s.card:ℝ) ≤ 120*((d:ℝ)+3)*E := by
      simpa only [E,mul_assoc] using hf
    have hg' : (M:ℝ)*(L r^p*c.bill η) ≤ 1144*(M:ℝ)*((d:ℝ)+3)*E := by
      convert hbill using 1
      unfold E
      ring
    have hl : 0 ≤ (180+56*(M:ℝ))*((d:ℝ)+3)*E := by positivity
    refine ⟨t,k,c.answer,h₁,h₂,h₃,h₄.trans ?_⟩
    unfold T
    have hrew : (B:ℝ)*L r^(p+1)*branch n r (p+1) (q+4) η = (B:ℝ)*E := by unfold E;ring
    rw [hrew]
    linarith [show ((M:ℝ)*L r^p)*c.bill η = (M:ℝ)*(L r^p*c.bill η) by ring]
  obtain ⟨t,k,ans,h1,h2,h3,h4⟩ := AspectGate.dispatch_exec e hs.le hpow hlog hb hcostFull hcostWide
  refine ⟨legal,hdata,value,k+1,t,ans,h1.run_compile hspan,h2,h3,?_⟩
  have hc := overhead r n q p hr hn hη
  have hactual : ((k+1:ℕ):ℝ) ≤ A*E := by
    have hc' : (AspectGate.clocks n q:ℝ)+259 ≤ (300+3*((q:ℝ)+4))*E := by
      simpa only [E,mul_assoc] using hc
    push_cast
    unfold A T at *
    linarith
  unfold E at hactual
  rw [←mul_assoc] at hactual
  exact hactual.trans ((hbound r n hr hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.le (by positivity)) (by positivity)))

end
end WMI.Cost.Unified


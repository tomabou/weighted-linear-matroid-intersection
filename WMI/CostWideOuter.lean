import WMI.CostWideImage

/-!
# Conditional RAM composition for the very-wide branch

A profile command (sorting + retained-set construction) and a single
reduced-scale command are parameters with explicit contracts, not
implemented here. Everything between them is fixed bytecode, including
materialization, bounded-word counting, countdown, and output lift.
Costs of profile construction are charged separately on its own run.
-/
namespace WMI.Cost.WideOuter
open WMI.RAM WMI.Contract WMI.Cold
open WMI.TensorPrune WMI.Cost.Wide WMI.Cost.Trace
noncomputable section

variable {F : Type} [Field F] {q b r n d P G S i : ℕ} {a : Problem F r n}
variable {e : F → Fin q} {s t : State b} {keep : Finset (Fin n)}
variable {lab : Fin keep.card ≃ Kept keep} {ha : a.admissible d}

def init := Cmd.seq Counter.count (.op (.alu .add 190 190 201))
def body (scale : Cmd) := Cmd.seq (block Counter.tick) scale
def loop (scale : Cmd) := Cmd.loop 190 (body scale)
def code (d : ℕ) (profile scale : Cmd) := Cmd.seq (Prepare.code d)
  (.seq profile (.seq Gather.code (.seq init (.seq (loop scale) LiftOutput.code))))

def extra (r n d k : ℕ) := d+22+15*n+8*r+Gather.clocks r k+
  (4*(First.top r n d).log2+16)+5*lengthBits r n d+1+LiftOutput.clocks r

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval,word_val,←Nat.mul_mod]

private theorem halve {x : ℕ} (h : x < 2^b) (hb : 1 < b) :
    Bin.eval .shr (word b x) (word b 1) = word b (x/2) := by
  have h1 := hb.trans Nat.lt_two_pow_self
  rw [Bin.eval,word_exact h,word_exact h1,ite_eq_left hb,Nat.shiftRight_eq_div_pow,pow_one]

omit [Field F] in
theorem count (h : WideImage.Image s e a d P G lab) (cap : First.Capacity a b d) (hr : 0<r) :
    ∃ t, Exec init s (4*(First.top r n d).log2+16) t ∧
      (t.reg 190).val = lengthBits r n d ∧ t.mem = s.mem := by
  have hx : 2*First.top r n d+1 < 2^b := cap.endFit
  have hv : Prepare.penaltyWord r ((n+2)^d) < 2^b := cap.endFit
  have hpos₀ : 0 < First.top r n d := by unfold First.top goalBound;positivity
  have hp : (execute Counter.clear s).reg 207 = word b (scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
      (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)))) (Bin.eval .mul (s.mem (word b 0))
      (s.mem (word b 1))) = _
    rw [h.h₀,h.h₁,add,mul,add,add];rfl
  have hw : s.mem (word b (scratch r n+n)) = word b (Prepare.penaltyWord r ((n+2)^d)) := by
    apply Fin.ext
    have hh := h.dummy ⟨0,hr⟩
    change (s.mem (word b (scratch r n+n))).val = _ at hh
    rw [hh,word_exact cap.endFit,Prepare.penalty_exact]
    rfl
  have hpos : Counter.Scanning (execute Counter.clear s) (First.top r n d) 0 := by
    refine ⟨rfl,rfl,?_⟩
    change Bin.eval .shr (Bin.eval .shr (s.mem (Bin.eval .add ((execute Counter.clear s).reg 207)
      (s.mem (word b 1)))) (word b 1)) (word b 1) = _
    rw [hp,h.h₁,add,hw,halve cap.endFit cap.prepare.bits,halve (by omega) cap.prepare.bits]
    have he : Prepare.penaltyWord r ((n+2)^d)/2 = First.top r n d := by
      unfold Prepare.penaltyWord First.top;omega
    rw [he]
  obtain ⟨u,hu,hc,hm⟩ := Counter.scan hpos cap.prepare.bits (by omega)
  have hone : u.reg 201 = word b 1 := by
    have hgen {p : Cmd} {s t : State b} {m : ℕ} (he : Exec p s m t)
        (hp : p = .loop 188 (block Counter.shift)) :
        t.reg 201 = s.reg 201 := by
      induction he with
      | stop => rfl
      | more _ h' _ _ ih =>
        injection hp with _ hs
        subst_vars
        rw [ih rfl]
        cases h' with
        | seq h₁ h₂ =>
          cases h₁
          cases h₂ with
          | seq h₃ h₄ => cases h₃;cases h₄;rfl
      | skip | op | seq | yes | no => cases hp
    exact (hgen hu rfl).trans rfl
  rw [show 4*(First.top r n d).log2+16=14+(4*(First.top r n d).log2+1)+1 by omega]
  refine ⟨_,Exec.seq (Exec.seq (block_exec Counter.clear s) hu) Exec.op,?_,hm⟩
  change (Bin.eval .add (u.reg 190) (u.reg 201)).val = _
  have hm' := Nat.log2_le_self (First.top r n d)
  have hc' : (First.top r n d).log2+1 < 2^b := by omega
  rw [hc,hone,add,Nat.zero_add,word_exact hc']
  rfl

/-- The physical-profile producer must preserve the cold and prepared
tapes; need not know the subsequent solver. Its charge depends on the
original size and is passed explicitly. -/
def Producer (e : F → Fin q) (a : Problem F r n) (d b : ℕ) (profile : Cmd) (budget : ℝ) :=
  ∀ {s : State b}, Prepare.Inv e a d (n+r) s →
    ∃ t steps keep P G, ∃ lab : Fin keep.card ≃ Kept keep,
      Exec profile s steps t ∧ (steps:ℝ) ≤ budget ∧ keep.card ≤ r^2 ∧
      ReplacementProfile a.left a.right a.weight keep ∧ WideImage.Profiled (r:=r) s t P G lab

/-- The included tick is the whole inter-scale *control* cost;
reset, rearrangement, eligible search and pivots are part of scale,
not postulated free. All output label correspondence uses lab's
actual profile order. -/
structure Kernel (e : F → Fin q) (ha : a.admissible d) (b : ℕ) (scale : Cmd)
    (η tariff : ℝ) where
  Ready : ∀ (keep : Finset (Fin n)) (_lab : Fin keep.card ≃ Kept keep) {i},
    Current a keep d i → State b → Prop
  start : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {P G} {s t : State b},
    WideImage.Image s e a d P G lab →
    Exec init s (4*(First.top r n d).log2+16) t →
    (t.reg 190).val = lengthBits r n d → t.mem = s.mem → Ready keep lab (seed keep ha) t
  step : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {i}
    {m : Current a keep d (i+1)} {s : State b},
    Ready keep lab m s → (s.reg 190).val = i+1 →
    ∃ t k, ∃ R : Wide.Round m, Exec scale (execute Counter.tick s) k t ∧
      (t.reg 190).val = i ∧ Ready keep lab R.finish t ∧
      (k:ℝ) ≤ tariff*ledger R.buffers ((r:ℝ)^η)
  finish : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep}
    {m : Current a keep d 0} {s : State b}, Ready keep lab m s →
    ∃ P S, LiftOutput.Input s P S (WideImage.label lab) (WideImage.basis lab m.b) ∧
      LiftOutput.Room b r keep.card P S

theorem loop_exec {scale : Cmd} {η tariff : ℝ} (K : Kernel e ha b scale η tariff)
    {m : Current a keep d i} (h : K.Ready keep lab m s) (hi : (s.reg 190).val=i) :
    ∃ t k, ∃ c : Wide.Chain a keep d i m,
      Exec (loop scale) s k t ∧ K.Ready keep lab c.finish t ∧
      (k:ℝ) ≤ 5*(i:ℝ)+1+tariff*c.bill η := by
  induction i generalizing s with
  | zero =>
    have hz : s.reg 190 = word b 0 := Fin.ext (by rw [hi,word_val,Nat.zero_mod])
    refine ⟨s,1,.done m,Exec.stop hz,h,?_⟩
    simp [Wide.Chain.bill]
  | succ i ih =>
    have hn : s.reg 190 ≠ word b 0 := by
      intro he;rw [he,word_val,Nat.zero_mod] at hi;omega
    obtain ⟨u,k,R,hu,hcnt,hr,hcost⟩ := K.step h hi
    obtain ⟨t,l,c,ht,hf,hres⟩ := ih hr hcnt
    have hout : Exec (body scale) s (3+k) u := Exec.seq (block_exec Counter.tick s) hu
    refine ⟨t,_,.more R c,Exec.more hn hout ht,hf,?_⟩
    rw [Wide.Chain.bill]
    push_cast
    linarith

/-- The same kept set witnesses the augmentation chain, sorted profile
correctness, selected columns, output lift, and actual clock bound. -/
theorem compiled (ha : a.admissible d) (e : F → Fin q) (profile scale : Cmd)
    (scratchExtra : ℕ) (η tariff budget : ℝ) :
    let p := compile (code d profile scale)
    let b := wordBits (factor p q d (d+6+scratchExtra)) n
    let data := inputWords e a
    Producer e a d b profile budget →
    Kernel e ha b scale η tariff →
    legalCode b p ∧ data.length < 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
    ∃ (t : State b) (steps : ℕ) (keep : Finset (Fin n))
      (c : Wide.Chain a keep d (lengthBits r n d) (seed keep ha)),
      run p steps (word b 0) (Contract.initial data) = some t ∧
      Contract.output b r n t c.answer ∧ a.correct c.answer ∧ keep.card ≤ r^2 ∧
      (steps:ℝ) ≤ budget + (extra r n d keep.card:ℝ) + tariff*c.bill η := by
  intro p b data prod K
  obtain ⟨legal,len,space,value,_⟩ := uniform e a p d (d+6+scratchExtra) ha.2.1 ha.2.2.1
  have hspan : (code d profile scale).span < 2^b := by
    have hl := legal.1
    rw [show p = compile (code d profile scale) by rfl, compile_length] at hl
    exact Nat.lt_of_succ_lt hl
  have hs : scratch r n < 2^b := (Nat.le_add_right _ _).trans_lt space
  have hn : n < 2^b := by unfold scratch right left at hs;omega
  have hdata : data.length < 2^b := len ▸ hs
  have hbase : scratch r n+(n+2)^(d+6) < 2^b :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega)
      (Nat.le_add_right (d+6) scratchExtra)) _) space
  have cap := First.capacity ha.1 ha.2.1 ha.2.2.1 hbase value
  obtain ⟨v,hv,hp⟩ := Prepare.full_run e a d cap.prepare
  obtain ⟨w,k,keep,P,G,lab,hw,hkt,hk,hprofile,hroom⟩ := prod hp
  obtain ⟨x,hx,img,_⟩ := WideImage.gather ha hbase hp hroom
  obtain ⟨y,hy,hi,hm⟩ := count img cap ha.1
  have hready := K.start img hy hi hm
  obtain ⟨z,l,c,hz,hr,hl⟩ := loop_exec K hready hi
  obtain ⟨P',S,hinput,hrm⟩ := K.finish hr
  obtain ⟨t,ht,hfinal⟩ := LiftOutput.execution hinput hrm hn
  rw [WideImage.decode] at hfinal
  have hcost : 1 ≤ LiftOutput.clocks r := by unfold LiftOutput.clocks;omega
  have he := Exec.seq hv (Exec.seq hw (Exec.seq hx (Exec.seq hy (Exec.seq hz ht))))
  refine ⟨legal,hdata,value,t,_,keep,c,he.run_compile hspan,hfinal,c.correct ha hprofile,hk,?_⟩
  unfold extra
  push_cast [Nat.cast_sub hcost]
  linarith

end
end WMI.Cost.WideOuter


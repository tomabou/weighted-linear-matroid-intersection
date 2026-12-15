import WMI.CostCounter

/-!
# Outer digit loop, relative to a one-scale implementation

This is a compositional lemma. A Kernel is *not* instantiated here.
The remaining algorithmic obligation is a single fixed Cmd implementing
one scale with the stated entry and exit refinements and instruction
bound. No proof of existence of such a Cmd is assumed globally or
concluded here. In particular this full-width loop has an n log n
overhead for unrestricted aspect ratios and does not cover filtering.
-/
namespace WMI.Cost.Outer

open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Trace
noncomputable section

variable {F : Type} [Field F] {q r n b d i : ℕ} {e : F → Fin q} {a : Problem F r n}
variable {s t : State b} {solve : Cmd} {η lanes τ : ℝ} {ha : a.admissible d}

def body (solve : Cmd) := Cmd.seq (block Counter.tick) (.seq Reset.code solve)
def repeatScales (solve : Cmd) := Cmd.loop 190 (body solve)
def code (d : ℕ) (solve : Cmd) := Cmd.seq (Boot.code d)
  (.seq Counter.count (.seq solve (.seq (repeatScales solve) Decode.code)))

def extra (r n d : ℕ) :=
  Boot.clocks r n d + (4*(First.top r n d).log2+15) +
    (First.top r n d).log2 * (Reset.clocks r n+4) + Decode.clocks r

/-- A terminal scale must realize the output basis, while a nonterminal
one must leave the arrays and bounds required by the reset. -/
def Posted (s : State b) : (i : ℕ) → Match a d i → Prop
  | 0, m => Decode.Input s m.b
  | _+1, m => Link.Resident (execute Counter.tick s) m

/-- A one-scale interface. Extra entry and exit predicates allow the
controller to track physical dictionary arrays or other internal state.
The tick and Reset bytecode are provided; the controller need not charge
for these twice. The scale cost, step and path counts must describe a
single execution and its own successor matching. -/
structure Kernel (e : F → Fin q) (ha : a.admissible d) (b : ℕ) (solve : Cmd)
    (η lanes τ : ℝ) where
  Ready : ∀ {i}, Match a d (i+1) → State b → Prop
  Closed : ∀ {i}, Match a d i → State b → Prop
  first : ∀ {s t : State b}, Boot.Image s e a d (Boot.first ha) →
    Exec Counter.count s (4*(First.top r n d).log2+15) t →
    (t.reg 190).val = (First.top r n d).log2 → t.mem = s.mem →
    Ready (i := (First.top r n d).log2) (Trace.start ha) t
  resume : ∀ {i} {m : Match a d (i+1)} {s t : State b}, Closed m s →
    (s.reg 190).val = i+1 → Exec Reset.code (execute Counter.tick s) (Reset.clocks r n-1) t →
    Link.Fresh (execute Counter.tick s) t m → Ready m t
  executeScale : ∀ {i} {m : Match a d (i+1)} {s : State b}, Ready m s →
    (s.reg 190).val = i → ∃ t k, ∃ (R : Round m), Exec solve s k t ∧
      (t.reg 190).val = i ∧ Posted t i R.finish ∧ Closed R.finish t ∧
      (k:ℝ) ≤ τ * ledger R.buffers ((r:ℝ)^η/lanes)

theorem iterate (K : Kernel e ha b solve η lanes τ) {m : Match a d i}
    (hp : Posted s i m) (h : K.Closed m s) (hi : (s.reg 190).val = i) :
    ∃ t k, ∃ (c : Chain a d i m), Exec (repeatScales solve) s k t ∧ Decode.Input t c.finish.b ∧
      (k:ℝ) ≤ (i:ℝ)*((Reset.clocks r n:ℝ)+4) + 1 + τ*c.bill η lanes := by
  induction i generalizing s with
  | zero =>
    have hz : s.reg 190 = word b 0 := by
      apply Fin.ext
      rw [hi,word_val,Nat.zero_mod]
    refine ⟨s,1,.done m,Exec.stop hz,hp,?_⟩
    simp [Chain.bill]
  | succ i ih =>
    have hn : s.reg 190 ≠ word b 0 := by
      intro he
      rw [he,word_val,Nat.zero_mod] at hi
      omega
    obtain ⟨u,hu,hf⟩ := Link.execution (show Link.Resident (execute Counter.tick s) m from hp)
    have hg := K.resume h hi hu hf
    have hcnt : (u.reg 190).val = i := by
      rw [Counter.reset_preserves hu]
      exact (Counter.step hi).1
    obtain ⟨w,k,R,hw,hwc,hwp,hwq,hk⟩ := K.executeScale hg hcnt
    obtain ⟨t,l,c,ht,v,hl⟩ := ih hwp hwq hwc
    have hb : Exec (body solve) s (3+(Reset.clocks r n-1+k)) w :=
      Exec.seq (block_exec Counter.tick s) (Exec.seq hu hw)
    refine ⟨t,_,.more R c,Exec.more hn hb ht,v,?_⟩
    have hc : 1 ≤ Reset.clocks r n := by unfold Reset.clocks; omega
    rw [Chain.bill]
    push_cast [Nat.cast_sub hc]
    linarith

/-- The halt is charged once; control and reset costs are outside
the sum of scale charges. The proof constructs the complete dependent
chain from local scale refinements, rather than taking it as an input. -/
theorem compiled (ha : a.admissible d) (e : F → Fin q) (solve : Cmd) (scratchExtra : ℕ) :
    let p := compile (code d solve)
    let b := wordBits (factor p q d (d+6+scratchExtra)) n
    let data := inputWords e a
    Kernel e ha b solve η lanes τ →
    legalCode b p ∧ data.length < 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
    ∃ (t : State b) (k : ℕ) (c : Chain a d (lengthBits r n d) (Trace.start ha)),
      run p k (word b 0) (Contract.initial data) = some t ∧
      Contract.output b r n t c.answer ∧ a.correct c.answer ∧
      (k:ℝ) ≤ (extra r n d:ℝ) + τ*c.bill η lanes := by
  intro p b data K
  obtain ⟨legal,len,space,value,hq⟩ := uniform e a p d (d+6+scratchExtra) ha.2.1 ha.2.2.1
  have hspan : (code d solve).span < 2^b := by
    have hl := legal.1
    unfold p at hl
    rw [compile_length] at hl
    exact Nat.lt_of_succ_lt hl
  have hs : scratch r n < 2^b := (Nat.le_add_right _ _).trans_lt space
  have hdata : data.length < 2^b := by
    unfold data
    rw [len]
    exact hs
  have hbase : scratch r n+(n+2)^(d+6) < 2^b :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega)
      (Nat.le_add_right (d+6) scratchExtra)) _) space
  have cap := First.capacity ha.1 ha.2.1 ha.2.2.1 hbase value
  obtain ⟨u,hu,raw⟩ := Boot.execution e ha.1 ha.2.1 ha.2.2.1 hbase value
  obtain ⟨v,hv,hi,hm⟩ := Counter.execution raw ha.1 cap
  have ready := K.first (Boot.image ha raw hs hq.le) hv hi hm
  obtain ⟨w,k,R,hw,hc,hp,hq',hk⟩ := K.executeScale ready hi
  obtain ⟨z,l,c,hz,done,hl⟩ := iterate K hp hq' hc
  obtain ⟨t,ht,out,correct⟩ := Decode.chain ha c done
  have he := Exec.seq hu (Exec.seq hv (Exec.seq hw (Exec.seq hz ht)))
  have hr := he.run_compile hspan
  refine ⟨legal,hdata,value,t,_,.more R c,hr,out,correct,?_⟩
  have hbc : 1 ≤ Boot.clocks r n d := by unfold Boot.clocks;omega
  have hdc : 1 ≤ Decode.clocks r := by unfold Decode.clocks;omega
  change _ ≤ (extra r n d:ℝ) + τ*(ledger R.buffers ((r:ℝ)^η/lanes) + c.bill η lanes)
  unfold extra
  push_cast [Nat.cast_sub hbc,Nat.cast_sub hdc]
  linarith

end
end WMI.Cost.Outer


import WMI.CostUnified
import WMI.PackedWalk

/-! Early exact rejection when the replacement profile has fewer than r
labels. This preserves the full-problem specification and lets the
compact numerical kernel use r≤k rather than undefined basis slots.
Only the native profile count is tested. -/
namespace WMI.Cost.WideOuter.Enough
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost.Trace WMI.Cost.Wide
open WMI.TensorPrune WMI.Packed.Walk
open WMI.Cost.WideOuter.Located
noncomputable section

variable {F : Type} [Field F] {q b r n d P G i : ℕ} {a : Problem F r n}
variable {e : F → Fin q} {s t : State b} {keep : Finset (Fin n)}
variable {lab : Fin keep.card ≃ Kept keep} {ha : a.admissible d}

structure Kernel (e : F → Fin q) (ha : a.admissible d) (b : ℕ) (scale : Cmd)
    (η tariff : ℝ) where
  Ready : ∀ (keep : Finset (Fin n)) (_lab : Fin keep.card ≃ Kept keep) {i},
    Current a keep d i → State b → Prop
  start : ∀ {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {P G} {t : State b},
    r≤keep.card → Image t e a d P G lab →
    (t.reg 190).val = lengthBits r n d → Ready keep lab (seed keep ha) t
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

def test : List Op :=
  [.lit 248 0,.load 249 248,.load 250 191,.alu .lt 248 250 249]
def reject : List Op := [.lit 249 0,.store 249 249]
def tail (scale : Cmd) := Cmd.seq Gather.code (.seq init (.seq (loop scale) LiftOutput.code))
def code (d : ℕ) (profile scale : Cmd) :=
  Cmd.seq (Prepare.code d) (.seq profile (.seq (block test) (.branch 248 (block reject) (tail scale))))

theorem infeasible (hp : ReplacementProfile a.left a.right a.weight keep) (thin : keep.card<r) :
    a.correct none := by
  apply hp.liftCorrect (result:=none)
  change ¬ ∃ f, WMI.GX.CommonBasis (restrict a.left keep) (restrict a.right keep) f
  rintro ⟨f,hf⟩
  have h := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin,Fintype.card_coe] at h
  omega

omit [Field F] in
theorem test_value (H : Gather.Input s P G (WideImage.label lab) r)
    (room : Gather.Room b r n keep.card P G) :
    (execute test s).reg 248=word b (if keep.card<r then 1 else 0) := by
  have hp := room.original
  have ht := room.profile
  have hs := room.endFit
  change Bin.eval .lt (s.mem (s.reg 191)) (s.mem (word b 0))=_
  rw [H.loadP,H.count,H.h₀,Bin.eval,word_exact (by omega : keep.card<2^b),word_exact (by omega : r<2^b)]

omit [Field F] in
theorem retained {start : State b}
    (H : WideImage.Profiled (r:=r) start s P G lab) :
    WideImage.Profiled (r:=r) start (execute test s) P G lab :=
  ⟨⟨H.input.loadP,H.input.loadG,H.input.h₀,H.input.h₁,H.input.count,H.input.label⟩,H.room,H.preserved⟩

theorem wide_exec (ha : a.admissible d) {profile scale : Cmd} {η τ budget : ℝ}
    (prod : Producer e a d b profile budget) (K : Kernel e ha b scale η τ)
    (hbase : scratch r n+(n+2)^(d+6) < 2^b) (value : ∀ v∈inputWords e a, v < 2^b) :
    ∃ (t : State b) (steps : ℕ) (keep : Finset (Fin n))
      (ans : Option (Fin r → Fin n)) (charges : ℝ),
      Exec (code d profile scale) (Contract.initial (inputWords e a)) steps t ∧
      output b r n t ans ∧ a.correct ans ∧ keep.card ≤ r^2 ∧
      (keep.card<r ∧ charges=0 ∨ ∃ c : Wide.Chain a keep d (lengthBits r n d) (seed keep ha),
        r≤keep.card ∧ ans=c.answer ∧ charges=c.bill η) ∧
      (steps:ℝ) ≤ budget + (WideOuter.extra r n d keep.card:ℝ) + τ*charges + 8 := by
  have hs : scratch r n < 2^b := (Nat.le_add_right _ _).trans_lt hbase
  have hn : n < 2^b := by unfold scratch right left at hs;omega
  have cap := First.capacity ha.1 ha.2.1 ha.2.2.1 hbase value
  obtain ⟨v,hv,hp⟩ := Prepare.full_run e a d cap.prepare
  obtain ⟨w,k,keep,P,G,lab,hw,hkt,hk,hprofile,hroom⟩ := prod hp
  let u := execute test w
  have htest : Exec (block test) w 4 u := block_exec _ _
  have flag := test_value hroom.input hroom.room
  have ready := retained hroom
  by_cases hthin : keep.card<r
  · have nz : u.reg 248≠word b 0 := by
      change (execute test w).reg 248≠_
      rw [flag,ite_eq_left hthin]
      exact wNonzero (lt_of_le_of_lt (Nat.succ_le_of_lt ha.1 |>.trans ha.2.1) hn) (by decide)
    let t := execute reject u
    have done : Exec (block reject) u 2 t := block_exec _ _
    have E : Exec (code d profile scale) (Contract.initial (inputWords e a)) _ t :=
      Exec.seq hv (Exec.seq hw (Exec.seq htest (Exec.yes nz done)))
    refine ⟨t,_,keep,none,0,E,?_,infeasible hprofile hthin,hk,.inl ⟨hthin,rfl⟩,?_⟩
    · exact State.write_eq _ _ _
    · unfold WideOuter.extra
      push_cast
      have hg : (0:ℝ)≤Gather.clocks r keep.card := by positivity
      have hl : (0:ℝ)≤LiftOutput.clocks r := by positivity
      linarith
  · have zero : u.reg 248=word b 0 := by
      change (execute test w).reg 248=_
      rw [flag,ite_eq_right hthin]
    obtain ⟨x,hx,img,_⟩ := WideImage.gather ha hbase hp ready
    obtain ⟨y,hy,hi,hm⟩ := WideOuter.count img cap ha.1
    have hready := K.start (by omega) (handoff ready hk hx img hy hm) hi
    obtain ⟨z,l,c,hz,hr,hl⟩ := loop_exec K hready hi
    obtain ⟨P',S,hinput,hrm⟩ := K.finish hr
    obtain ⟨t,ht,hfinal⟩ := LiftOutput.execution hinput hrm hn
    rw [WideImage.decode] at hfinal
    have hcost : 1 ≤ LiftOutput.clocks r := by unfold LiftOutput.clocks;omega
    have go := Exec.seq hx (Exec.seq hy (Exec.seq hz ht))
    have he : Exec (code d profile scale) (Contract.initial (inputWords e a)) _ t :=
      Exec.seq hv (Exec.seq hw (Exec.seq htest (Exec.no zero go)))
    refine ⟨t,_,keep,c.answer,c.bill η,he,hfinal,c.correct ha hprofile,hk,
      .inr ⟨c,by omega,rfl,rfl⟩,?_⟩
    unfold WideOuter.extra
    push_cast [Nat.cast_sub hcost]
    linarith

end
end WMI.Cost.WideOuter.Enough

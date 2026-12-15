import WMI.PivotScaleBlocks
import WMI.PivotRegisterRates
import WMI.GXInvoice

/-! One full scale from finite `Stage` input, without an admissibility
hypothesis on an artificial subproblem. -/
namespace WMI.PivotCache.ScaleLoop
open WMI.RAM WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Cost WMI.Cost.Trace
open WMI.Search WMI.Search.Cut Finset
open WMI.PivotCache.Rebase.Register (light heavy roots roots_range)
variable {E F : Type} [Field F] [Fintype E] [DecidableEq E] [DecidableEq F]
  {r w b k l i cap a : ℕ} {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁}
  {u z u' : Stage c E E} {es : List Event} {s t v : State b}
  {xs : List (Stage.Receipt c E E)} {τ : List Cost.Entry} {lap finish : Cmd}
  {I : Stage c E E → ℕ → State b → Prop}
  {Done : Stage c E E → State b → Prop}
  {Γ K U V R ρ σ : ℝ}

noncomputable def sumCap (r : ℕ) (Γ K U V R : ℝ) :=
  3*(r:ℝ)*Γ + K*(19*r*logCharge r) + 12*r*logCharge r*charge r U V + 5*Real.sqrt r*R

structure Rates (r w : ℕ) (Γ K U V R ρ σ : ℝ) : Prop where
  pos : 0≤ρ
  mult : 0≤σ
  setup : 0≤Γ
  pivot : 0≤U
  unit : 0≤R
  startup : Γ≤σ*light r w ρ
  search : K≤σ*light r w ρ
  localCost : U≤σ*light r w ρ
  flush : V≤σ*heavy r w ρ
  restart : R≤σ*heavy r w ρ

variable {labels : List E} {hl : ∀ e, e ∈ labels} {cut : ℕ}

set_option maxHeartbeats 1200000 in
theorem Service.counted (A : Service w lap finish I Done Γ K U V R)
    (M : Rates r w Γ K U V R ρ σ)
    (h : I (Priority.boot c hl cut) 0 s)
    (path : (Priority.boot c hl cut).Journey xs z)
    (steps : Stage.Blocks (Priority.boot c hl cut) xs z k) :
    ∃ q : Stage.Statement c w,
      Stage.Paid (Priority.boot c hl cut) xs z steps.finish q ∧ amount Γ K U V R steps 0 ≤ sumCap r Γ K U V R := by
  obtain ⟨paths,final,link⟩ := path.successes A.pos steps.finish
  have len := (A.control h).2.2.1
  have init : (Priority.boot c hl cut).state.deficit=r := c.initial_deficit
  let D : Stage.Debit c E E := Stage.Debit.canonical A.pos
  let st := steps.steps D A.pos A.wide len.le init
  let L := path.buffers steps st rfl paths link
  have hp : st.perfect=z.q.hp.finish steps.finish := steps.all_slots D A.pos A.wide len.le init
  have hal : paths.last=st.perfect.b := by rw [hp,final]
  let q : Stage.Statement c w := ⟨st,paths,hal,L⟩
  refine ⟨q,⟨path,hp,link,D,k,steps,len,init,rfl,rfl,rfl⟩,?_⟩
  have count : (∑ i ∈ range steps.size, ((steps.epochs i).length:ℝ)) ≤ 3*(r:ℝ) := by
    have eq : (∑ i ∈ range steps.size, (steps.epochs i).length) = st.scale.epochCount :=
      sum_congr rfl fun i hi => (steps.replay_length D len.le (mem_range.mp hi)).symm
    exact_mod_cast (eq.trans_le st.scale.epoch_bound)
  have piv : (∑ i ∈ range steps.size, (steps.flushLeft i:ℝ)) ≤ 12*r*logCharge r := by
    have le : (∑ i ∈ range steps.size, steps.flushLeft i) ≤ paths.paths.pivots :=
      (sum_le_sum fun i _ => Nat.le_add_right (L.left i) (L.right i)).trans_eq L.split
    refine le_trans ?_ paths.paths.pivots_le
    exact_mod_cast le
  unfold amount sumCap group
  simp only [Nat.zero_add]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_mul, ← mul_sum, ← sum_mul, sum_const, card_range,nsmul_eq_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact mul_le_mul_of_nonneg_right count M.setup
  · exact mul_le_mul_of_nonneg_left st.scale.charge_exhaustion A.root
  · exact mul_le_mul_of_nonneg_right piv (by unfold charge;have := M.pivot;have := A.full;positivity)
  · exact mul_le_mul_of_nonneg_right st.scale.steps_sqrt M.unit

omit [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem Rates.paid (M : Rates r w Γ K U V R ρ σ) (q : Stage.Statement c w) :
    sumCap r Γ K U V R + 3*(σ*(r*light r w ρ)) ≤
      102*L r*σ*ledger q.buffers ρ := by
  have hr := q.steps.rankPos
  have hρ := M.pos
  have hσ := M.mult
  have l := logCharge_ge r
  have m : 0≤logCharge r := le_trans (by norm_num) l
  have hs : 1≤Real.sqrt r := Real.one_le_sqrt.mpr (by exact_mod_cast hr)
  have hv : 0≤σ*light r w ρ := by unfold light;positivity
  have hw : 0≤σ*heavy r w ρ := by unfold heavy;positivity
  have cmp : heavy r w ρ ≤ light r w ρ*blockSize r := by
    have hb := (blockSize_bounds hr).1
    have x : (r:ℝ) ≤ Real.sqrt r*blockSize r := by
      exact (Real.mul_self_sqrt (Nat.cast_nonneg r)).symm.le.trans
        (mul_le_mul_of_nonneg_left hb (by positivity))
    unfold heavy light
    linarith only [mul_le_mul_of_nonneg_left x (by positivity : 0≤w*ρ),
      mul_le_mul_of_nonneg_left (hs.trans hb) (Nat.cast_nonneg (α:=ℝ) w)]
  have flow : charge r U V ≤ 2*(σ*light r w ρ) := by
    have inc := M.flush.trans (mul_le_mul_of_nonneg_left cmp hσ)
    rw [←mul_assoc,←div_le_iff₀ (by unfold blockSize;positivity : (0:ℝ)<blockSize r)] at inc
    unfold charge
    linarith only [M.localCost,inc]
  have a := mul_le_mul_of_nonneg_left M.startup (by positivity : 0≤3*(r:ℝ))
  have b := mul_le_mul_of_nonneg_right M.search (by positivity : 0≤19*(r:ℝ)*logCharge r)
  have c := mul_le_mul_of_nonneg_left flow (by positivity : 0≤12*(r:ℝ)*logCharge r)
  have d := mul_le_mul_of_nonneg_left M.restart (by positivity : 0≤5*Real.sqrt r)
  have w₁ := mul_le_mul_of_nonneg_left l (by positivity : 0≤r*(σ*light r w ρ))
  have w₂ := mul_le_mul_of_nonneg_left l (by positivity : 0≤Real.sqrt r*(σ*heavy r w ρ))
  have low : Real.sqrt r*heavy r w ρ+r*light r w ρ ≤ ledger q.buffers ρ :=
    q.paths.tariff_floor q.buffers hρ
  have bnd : 51*logCharge r≤102*L r := by linarith only [logCharge_le r]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right bnd hσ) low
    (by unfold light heavy;positivity) (by have := L_pos r;positivity))
  unfold sumCap
  linarith only [a,b,c,d,w₁,w₂,mul_nonneg (show 0≤Real.sqrt r by positivity) hw,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hv]

theorem Service.execute (A : Service w lap finish I Done Γ K U V R)
    (M : Rates r w Γ K U V R ρ σ)
    (h : I (Priority.boot c hl cut) 0 s)
    (tx : (program lap finish).span<2^b) :
    ∃ xs, ∃ z : Stage c E E, ∃ full : z.state.deficit=0, ∃ q : Stage.Statement c w,
      Stage.Paid (Priority.boot c hl cut) xs z full q ∧
      ∃ t a, Exec (program lap finish) s a t ∧
        RAM.run (compile (program lap finish)) (a+1) (word b 0) s=some t ∧ Done z t ∧
        ((a+1:ℕ):ℝ)+3*(σ*(r*light r w ρ))≤102*L r*σ*ledger q.buffers ρ := by
  obtain ⟨xs,z,path,_,_,_,_⟩ := Priority.digit c hl cut A.pos
  obtain ⟨k,⟨steps⟩⟩ := path.split
  obtain ⟨q,pay,bill⟩ := A.counted M h path steps
  obtain ⟨t,a,run,done,rate⟩ := A.blocks h steps 0
  exact ⟨xs,z,steps.finish,q,pay,t,a,run,run.run_compile tx,done,
    (add_le_add_left (rate.trans bill) _).trans (M.paid q)⟩

end WMI.PivotCache.ScaleLoop

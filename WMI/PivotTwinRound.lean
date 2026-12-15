import WMI.PivotTwinLoop
import WMI.CostFull
import WMI.GXBilled

/-!
# Full-width scale clock for the numerical loop

A single linear materialization per entry and exit is affordable for any
paid scale: every tight augmentation enters at least one column. This is
not a license to do the same linear scan on every epoch.
-/
namespace WMI.PivotCache.Twin.Loop
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut WMI.Search.Emit WMI.Cost.Trace
open Finset
variable {F : Type} [Field F] {b q r n g h d i k p y : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}

theorem enters {E : Type} {w : E → ℤ} {x y : E ⊕ Fin r → ℤ}
    {s t : E ⊕ Fin r} {ins outs : List E} (h : Tight w x y s t ins outs) :
    1 ≤ ins.length := by cases h <;> simp

theorem materialize (R : Round m) {σ : ℝ} (nonneg : 0≤σ) :
    (r:ℝ)*n ≤ ledger R.buffers σ := by
  have H : r ≤ R.paths.paths.pivots := by
    have he : r ≤ ∑ j ∈ range r, R.paths.paths.entering j := by
      calc
        r = ∑ _j ∈ range r,(1:ℕ) := by simp
        _ ≤ _ := by
          refine sum_le_sum (fun j hj => ?_)
          have hj' := mem_range.mp hj
          simp only [Successes.paths,dite_eq_left hj']
          exact enters (R.paths.tight ⟨j,hj'⟩)
    unfold Paths.pivots;omega
  have piv : (r:ℝ) ≤ R.paths.paths.pivots := by exact_mod_cast H
  have hm : 0 ≤ R.steps.scale.mass := by
    unfold Cost.Scale.mass Epochs.mass
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have work : (r:ℝ) ≤ workEvents R.steps.scale R.paths.paths := by
    unfold workEvents
    exact piv.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  refine (mul_le_mul work ?_ (Nat.cast_nonneg n) ((Nat.cast_nonneg _).trans work)).trans
    (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ R.buffers.fullEvents *
      ((n+r:ℕ)+(n+r:ℕ)*(r:ℝ)*σ)))
  exact (Nat.cast_le.mpr (Nat.le_add_right n r)).trans (le_add_of_nonneg_right (by positivity))

theorem lanes (r n y : ℕ) : 0 < Full.lanes n r y ∧ Full.lanes n r y ≤ chargedLanes r n := by
  unfold Full.lanes
  split
  · refine ⟨by norm_num,?_⟩
    unfold chargedLanes
    split
    · exact Cost.L_ge _
    · exact le_rfl
  next h =>
    have ht : r^3 ≤ n := by
      by_cases hz : r=0
      · simp [hz]
      exact (Nat.pow_le_pow_right (by omega : 0<r) (show 3 ≤ 3*(y+4) by omega)).trans (le_of_not_ge h)
    exact ⟨Cost.L_pos _,by rw [chargedLanes,ite_eq_left ht];rfl⟩

noncomputable def factor (η : ℝ) (r n y : ℕ) := (r:ℝ)^η / Full.lanes n r y

theorem factor_pos (hr : 0 < r) : 0 < factor η r n y :=
  div_pos (by positivity) (lanes r n y).1

theorem aligned (R : Round m) (hr : 0 < r) (y : ℕ) :
    ledger R.buffers (multiplier η r n) ≤ ledger R.buffers (factor η r n y) := by
  have hm : 0 ≤ R.steps.scale.mass := by
    unfold Cost.Scale.mass Epochs.mass
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have work : 0 ≤ workEvents R.steps.scale R.paths.paths := by unfold workEvents;positivity
  have rate : multiplier η r n ≤ factor η r n y :=
    div_le_div_of_nonneg_left (by positivity) (lanes r n y).1 (lanes r n y).2
  unfold ledger
  gcongr


/-- One list of operations, irrespective of which digit and matching
are currently represented by the data. -/
structure Routines where
  enter : Cmd
  probe : Cmd
  update : Cmd
  report : Cmd

def Routines.inner (D : Routines) (P : Engines e η g h) :=
  Cmd.seq (.loop 143 (.seq (P.period D.probe) D.update)) P.boundary

def Routines.core (D : Routines) (P : Engines e η g h) :=
  Cmd.seq D.enter (.seq (D.inner P) D.report)

def Routines.solve (D : Routines) (P : Engines e η g h) :=
  Spill.wrap P.reserve (D.core P)

variable [DecidableEq F] {D : Routines} {τ : ℝ}

abbrev Location (m : Match a d (i+1)) (b : ℕ) :=
  Site (round m) (Solver.Ground n r) (Solver.Ground n r) n b

/-- The chosen `Site` can refine dynamic memory layouts, but neither
`engine` nor `refresh` is allowed to depend on the digit, rank or input.
The four local obligations are separately charged. -/
structure Ports (P : Engines e η g h) (D : Routines) (ha : a.admissible d)
    (hb : logUnit n ≤ b) (y : ℕ) (τ : ℝ) where
  positive : 0 ≤ τ
  text : (D.solve P).span < 2^b
  capacity : P.cell n < 2^b
  active : ∀ {i}, Match a d (i+1) → Prop
  before : ∀ {i}, Match a d (i+1) → State b → Prop
  after : ∀ {i}, Match a d i → (Word b → Word b) → Prop
  cold : ∀ {s t : State b}, Boot.Image s e a d (Boot.first ha) →
    t.mem = s.mem → before (i:=(First.top r n d).log2) (Trace.start ha) t
  resume : ∀ {i} {m : Match a d (i+1)} {s t : State b}, after m s.mem →
    (s.reg 190).val = i+1 → Exec Reset.code (execute Counter.tick s) (Reset.clocks r n-1) t →
    Link.Fresh (execute Counter.tick s) t m → before m t
  current : ∀ {i} {m : Match a d (i+1)} {s : State b}, before m s → active m ∧ Header s n
  place : ∀ {i}, (m : Match a d (i+1)) → Location m b
  site : ∀ {i} (m : Match a d (i+1)), active m →
    (place m).engine=D.probe ∧ (place m).refresh=D.update ∧
    Local P (place m) (Seed.index r n) finSumFinEquiv finSumFinEquiv hb
  enter : ∀ {i} (m : Match a d (i+1)) {s v : State b}, before m s →
    (s.reg 190).val=i → Exec (Spill.save P.reserve) s (P.reserve+7) v →
    Spill.Parked v P.reserve n (s.reg 190) →
    (∀ z : Word b, z.val ≠ P.cell n → v.mem z=s.mem z) →
    ∃ B t k, Exec D.enter v k t ∧ (k:ℝ) ≤ τ*(r*n:ℕ) ∧ B.Empty ∧
      Ready P (place m) (Seed.index r n) finSumFinEquiv finSumFinEquiv
        (s.reg 190) hb (boot (round m) Solver.cover 0) B t
  search : ∀ {i} (m : Match a d (i+1)) {out : Solver.Phase m}
    {xs : List (Solver.Phase m × ℕ × List Event)} {full : out.state.deficit=0}
    {R : Round m}, active m →
    Stage.Paid (boot (round m) Solver.cover 0) xs out full (Solver.charges R) →
    ((xs.map (place m).fee).sum:ℝ) ≤ τ * ledger R.buffers (factor η r n y)
  report : ∀ {i} (m : Match a d (i+1)) (out : Solver.Phase m) (full : out.state.deficit=0)
    {T : Book F r n} {s : State b}, active m →
    Final P (place m) (Seed.index r n) finSumFinEquiv finSumFinEquiv (word b i) hb out T s →
    ∃ t k, Exec D.report s k t ∧ (k:ℝ) ≤ τ*(r*n:ℕ) ∧ Header t n ∧
      t.mem (word b (P.cell n))=s.mem (word b (P.cell n)) ∧
      Outer.Posted (t.put 190 (word b i)) i (Solver.close m out full) ∧
      after (Solver.close m out full) t.mem


noncomputable def allocation (P : Engines e η g h) (τ : ℝ) :=
  3*τ + P.mult + 2*P.reserve + 15

/-- Charge each component against its own digit's realized step
ledger. No witness for the number or sequence of successful searches
is required of any callback. -/
theorem Ports.execute (U : Ports P D ha hb y τ)
    (before : U.before m s) (ctr : (s.reg 190).val=i) :
    ∃ t k, ∃ R : Round m, Exec (D.solve P) s k t ∧ (t.reg 190).val=i ∧
      Outer.Posted t i R.finish ∧ U.after R.finish t.mem ∧
      (k:ℝ) ≤ allocation P τ * ledger R.buffers (factor η r n y) := by
  obtain ⟨active,hd⟩ := U.current before
  obtain ⟨v,store,held,frame,_,_⟩ := Spill.park P.reserve hd U.capacity
  obtain ⟨B,z,k₀,enter,t₀,empty,H⟩ := U.enter m before ctr store held frame
  obtain ⟨probe,update,V⟩ := U.site m active
  obtain ⟨xs,out,walk,_,_,full,_⟩ := digit (round m) Solver.cover 0 ha.1
  obtain ⟨statement,proof⟩ := walk.invoice ha.1 (Nat.le_add_left r n)
    Solver.length full (Stage.Debit.canonical ha.1)
  let R : Round m := ⟨statement.steps,statement.paths,statement.aligned,statement.buffers⟩
  have ledgered : Stage.Paid (boot (round m) Solver.cover 0) xs out full (Solver.charges R) := proof
  obtain ⟨u,T,k₁,run,_,done,t₁⟩ := V.paid U.capacity H empty (Nat.le_add_right _ _) ledgered
  have eq : s.reg 190 = word b i := by rw [←ctr,word_round]
  have parked := done.saved
  rw [eq] at done
  obtain ⟨v',k₂,report,t₂,header,same,posted,after⟩ := U.report m out full active done
  rw [←Solver.endpoint ledgered] at posted after
  have inside : Exec (D.inner P) z k₁ u := by
    simpa only [code,body,probe,update,Routines.inner] using run
  have core : Exec (D.core P) v (k₀+(k₁+k₂)) v' := .seq enter (.seq inside report)
  have intact : Spill.Parked v' P.reserve n (s.reg 190) := same.trans parked
  obtain ⟨t,go,_,digit',post,mem,_⟩ := Spill.executeScale R store core ctr header intact posted U.text
  refine ⟨t,_,R,go,digit',post,by rw [mem];exact after,?_⟩
  have pos := factor_pos (η:=η) (y:=y) (n:=n) ha.1
  have credit := mul_le_mul_of_nonneg_left (materialize R pos.le) U.positive
  have prices := U.search m active ledgered
  have extra := mul_le_mul_of_nonneg_left (aligned (η:=η) R ha.1 y) P.positive.le
  change ((k₁+1:ℕ):ℝ) ≤ ((xs.map (U.place m).fee).sum:ℝ) + P.mult*ledger R.buffers
    (multiplier η r n) at t₁
  have amount : ((k₀+(k₁+k₂):ℕ):ℝ) ≤ (3*τ+P.mult)*ledger R.buffers (factor η r n y) := by
    push_cast at t₀ t₁ t₂ prices ⊢
    linarith only [credit,prices,extra,t₀,t₁,t₂]
  exact (Nat.cast_le.mpr (by omega)).trans
    (Spill.charged R (ha.1.trans_le ha.2.1) pos.le amount P.reserve)

/-- A constructive reduction to local support, pricing, and boundary
images. This theorem does **not** assert that `Ports` is inhabited. -/
def Ports.kernel (U : Ports P D ha hb y τ) :
    Outer.Kernel e ha b (D.solve P) η (Full.lanes n r y) (allocation P τ) where
  Ready := fun m s => U.before m s
  Closed := fun m s => U.after m s.mem
  first := fun boot _ _ mem => U.cold boot mem
  resume := fun held c go fresh => U.resume held c go fresh
  executeScale := fun entry tick => U.execute entry tick

end WMI.PivotCache.Twin.Loop

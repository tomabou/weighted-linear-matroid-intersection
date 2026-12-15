import WMI.PivotRebaseEndpoint

/-!
# Reduction of the full numerical scale kernel to live local services

The commands deciding cold versus warm entry, committing both dictionaries,
writing the matching and re-initializing slot arrays are fixed here. An
implementation of support setup, the search engine, and the local response
is *not* assumed to exist. Its precise remaining obligations are stated in
`Services`, including one common code image and a charge on actual receipts.
The clock/price induction, including the numeric fit of the next Double, is
internal. The callback is responsible for updating the actual two signed
words, not for proving a final matching or an aggregate price certificate.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.PivotCache.Twin.Loop WMI.GX WMI.GX.Net.Priority WMI.Search
variable {F : Type} [Field F] {b q r n g h d i k y j : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η τ : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}

structure Calls where
  setup : Cmd
  probe : Cmd
  update : Cmd

def Calls.pack (D : Calls) (P : Engines e η g h) (j : ℕ) : Routines :=
  ⟨.seq (entrance P j) D.setup,D.probe,D.update,report e g h⟩

noncomputable def amount (P : Engines e η g h) (d j : ℕ) (τ : ℝ) :=
  τ + rate P d j + (212+cost q g h:ℕ)

variable [DecidableEq F] {D : Calls}

structure Services (P : Engines e η g h) (D : Calls) (ha : a.admissible d)
    (hb : logUnit n ≤ b) (j y : ℕ) (τ : ℝ) where
  config : Config P n b
  positive : 0 ≤ τ
  text : ((D.pack P j).solve P).span < 2^b
  room : Range r n d b
  place : ∀ {i}, (m : Match a d (i+1)) → Location m b
  site : ∀ {i} (m : Match a d (i+1)), Active m →
    (place m).engine=D.probe ∧ (place m).refresh=D.update ∧
    Local P (decorate m (place m)) (Seed.index r n) finSumFinEquiv finSumFinEquiv hb
  install : ∀ {i} (m : Match a d (i+1)) {s : State b}, Active m → Armed P ha hb j m s →
    ∃ t k, Exec D.setup s k t ∧ (k:ℝ) ≤ τ*(r*n:ℕ) ∧ Protected P s t r n ∧
      (t.reg 143).val=r ∧ (place m).image (initial m) (book m) t ∧ Sheet (initial m) t
  search : ∀ {i} (m : Match a d (i+1)) {out : Solver.Phase m}
    {xs : List (Solver.Phase m × ℕ × List Event)} {full : out.state.deficit=0}
    {R : Round m}, Active m →
    Stage.Paid (initial m) xs out full (Solver.charges R) →
    ((xs.map (place m).fee).sum:ℝ) ≤ τ * ledger R.buffers (factor η r n y)

theorem Services.positive' (U : Services P D ha hb j y τ) : 0≤amount P d j τ := by
  have := U.positive
  unfold amount;positivity

noncomputable def Services.ports (U : Services P D ha hb j y τ) :
    Ports P (D.pack P j) ha hb y (amount P d j τ) where
  positive := U.positive'
  text := U.text
  capacity := U.config.fit
  active := fun {i} m => Active m ∧ i ≤ (First.top r n d).log2
  before := fun m s => Active m ∧ Incoming P ha hb m s
  after := fun m mem => Active m ∧ Outgoing P hb m mem
  cold := by
    intro s t H mem
    refine ⟨active_start ha,.cold (SeedRAM.ColdStart.retain H.raw ?_ (fun z _ => congrFun mem _))⟩
    exact (Seed.space ha.1 (U.config.low ha).2).1
  resume := by
    intro i m s t H _ _ fresh
    exact ⟨H.1,restart U.config ha H.2 fresh⟩
  current := by
    intro i m s H
    have h := H.2.index U.config
    exact ⟨⟨H.1,h.1⟩,h.2.cols⟩
  place := fun m => decorate m (U.place m)
  site := fun m active => U.site m active.1
  enter := by
    intro i m s v I ctr _ parked fr
    have eq : s.reg 190=word b i := by rw [←ctr,word_round]
    rw [eq] at parked ⊢
    obtain ⟨w,k,hk,rate',W⟩ := Rebase.enter U.config I.2 parked fr j
    obtain ⟨t,l,hl,pay,save,deficit,image,stored⟩ := U.install m I.1 W
    have T := W.cache.frame save.hdr save.tags save.banks
    have clean : (book m).Empty := fun _ => rfl
    refine ⟨book m,t,_,.seq hk hl,?_,clean,T,Rebase.aligned ha m,Book.clean clean,
      save.digit.trans W.digit,deficit.trans (round m).initial_deficit.symm,image,Stamp.begin I.1 ha.1,stored⟩
    have hk' : (k:ℝ) ≤ (rate P d j:ℝ)*(r*n:ℕ) := by exact_mod_cast rate'
    rw [Nat.cast_add]
    exact (add_le_add hk' pay).trans (by
      rw [←add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold amount
      rw [add_comm (rate P d j:ℝ)]
      exact le_add_of_nonneg_right (by positivity))
  search := by
    intro i m out xs full R H paid
    have bill := U.search m H.1 paid
    have lo := factor_pos (η:=η) (y:=y) (n:=n) ha.1
    have key : 0 ≤ ledger R.buffers (factor η r n y) :=
      (show (0:ℝ)≤(r:ℝ)*n by positivity).trans (materialize R lo.le)
    exact bill.trans (mul_le_mul_of_nonneg_right (by
      unfold amount
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) key)
  report := by
    intro i m out full T s H last
    obtain ⟨active,info,room⟩ := Rebase.posted ha last U.config U.room H.1 full
    obtain ⟨t,k,ht,hk,V,mem,posted⟩ :=
      report_exec full last.packed last.aligned last.empty U.config.alphabet U.config.bits U.config.fit info room
    refine ⟨t,k,ht,?_,V.cols,mem,posted,active,H.2,t,rfl,V⟩
    have hk' : (k:ℝ) ≤ ((212+cost q g h:ℕ):ℝ)*(r*n:ℕ) := by exact_mod_cast hk
    have pos := U.positive
    exact hk'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

/-- A fixed executable outer scale kernel, conditional only on the
local service implementation, including its live endpoint writes. -/
noncomputable def Services.kernel (U : Services P D ha hb j y τ) :
    Outer.Kernel e ha b ((D.pack P j).solve P) η (Full.lanes n r y)
      (allocation P (amount P d j τ)) := U.ports.kernel

end WMI.PivotCache.Rebase

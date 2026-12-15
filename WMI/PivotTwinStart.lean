import WMI.PivotTwinBill

/-!
# Cold hand-off to the numerical search controller

No exchange pair, cursor, seed list or base address is an extra input.
The setup deliberately leaves a polynomial-size interval between the
upper lease and the live probe stack. Writing the engine-specific
support data into this reserved interval is a separate operation.
-/
namespace WMI.PivotCache.Twin
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.GX WMI.GX.Net WMI.GX.Net.Priority
open WMI.Search WMI.Search.Cut WMI.Search.Emit
variable {F : Type} [Field F] {b q r n g h a j d : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ}
  {B : Book F r n} {P : Engines e η g h}
  {D : Problem F r n} {ha : D.admissible d}

def Engines.tier (P : Engines e η g h) (a : ℕ) :=
  Bank.next q h (P.lease true)+a+1

theorem Engines.span (P : Engines e η g h) (a : ℕ) (H : Space q r n g h) :
    P.stop r n + (n+2)^a ≤ ptr (P.tier a) n := by
  let y := Bank.next q h (P.lease true)
  have hy : P.stop r n ≤ (n+2)^y := Bank.apart H.pos H.rank H.right q _
  have hx := hy.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right y a))
  have hz := Nat.pow_le_pow_right (by omega : 0 < n+2) (Nat.le_add_left a y)
  have hu := Nat.mul_le_mul_left ((n+2)^(y+a)) (show 2 ≤ n+2 by omega)
  change _ ≤ (n+2)^(y+a+1)
  rw [pow_succ];omega

theorem Engines.top (P : Engines e η g h) (a : ℕ) (H : Space q r n g h) :
    Emit.queue (ptr (P.tier a) n) r (n+r) + Stage.eventMax r (n+r) ≤
      ptr (P.tier a + 1) n := by
  have hr := H.pos
  have hn := H.rank
  have hT : 5 ≤ P.tier a := by
    have := H.right
    unfold Engines.tier Bank.next
    omega
  have hp : 113 ≤ (n+2)^(P.tier a) :=
    (show 113 ≤ 3^5 by decide).trans
      ((Nat.pow_le_pow_left (by omega : 3 ≤ n+2) _).trans (Nat.pow_le_pow_right (by omega) hT))
  have hM := Nat.mul_le_mul_right n hp
  unfold Emit.queue Emit.tape Emit.scratch Stage.eventMax ptr
  rw [pow_succ,Nat.mul_add ((n+2)^(P.tier a)) n 2]
  omega

def hooks : List Op :=
  [.lit 91 5,.alu .mul 91 91 102,.alu .add 100 100 91,
   .alu .add 91 102 140,.alu .mul 92 102 91,.alu .add 100 100 92,.alu .add 100 100 92,
   .alu .add 178 100 91,.alu .add 179 178 91,.alu .add 179 179 91,.mov 142 90]

def prepare (j : ℕ) := Cmd.seq (block SeedRAM.ColdStart.position)
  (.seq (block (Bank.position j)) (block hooks))

abbrev job (r n j : ℕ) : SeedRAM.Job :=
  ⟨SlotsInit.index false r n,(First.layout r n).key,ptr j n,r,n+r,0,0,r,1⟩

theorem job_match (ha : D.admissible d) :
    (SeedRAM.ColdStart.start ha).seedJob (SlotsInit.index false r n)
      (First.layout r n).key (ptr j n) 0 = job r n j := by
  have hlen : (SeedRAM.ColdStart.start ha).q.labels.length = n+r := GX.Solver.length
  have hdef : (SeedRAM.ColdStart.start ha).state.deficit = r := (Boot.first ha).initial_deficit
  rw [Stage.seedJob,hlen,hdef];rfl

theorem header_hooks (rows : s.mem (word b 0)=word b r)
    (cols : s.mem (word b 1)=word b n) (j : ℕ) :
    ∃ t, Exec (prepare j) s (j+41) t ∧ t.mem = s.mem ∧
      SeedRAM.Args t (job r n j) ∧
      t.reg 178 = word b (SlotsInit.inv false r n) ∧
      t.reg 179 = word b (SlotsInit.inv true r n) := by
  let i := execute SeedRAM.ColdStart.position s
  have arg : SeedRAM.Args i (SeedRAM.ColdStart.job r n) := SeedRAM.ColdStart.place rows cols
  let v := execute (Bank.position j) i
  obtain ⟨hv,mem,pr⟩ := Bank.position_exec j (show Header i n from cols)
  have nw : v.reg 102 = word b r := (pr 102 (by decide) (by decide) (by decide)
    (by decide)).trans arg.rows
  have ww : v.reg 140 = word b (n+r) := (pr 140 (by decide) (by decide) (by decide)
    (by decide)).trans arg.limit
  have base : v.reg 100 = word b (Slots.base r n + 8*r) := (pr 100 (by decide) (by decide)
    (by decide) (by decide)).trans arg.labels
  let t := execute Twin.hooks v
  have step : t.reg 91 = word b (Seed.cols r n) := by
    change Bin.eval .add (v.reg 102) (v.reg 140) = _
    rw [nw,ww,wAdd]
  have delta : t.reg 92 = word b (r*Seed.cols r n) := by
    change Bin.eval .mul (v.reg 102) (t.reg 91) = _
    rw [nw,step,wMul]
  have anchor : t.reg 100 = word b (SlotsInit.index false r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (v.reg 100)
      (Bin.eval .mul (word b 5) (v.reg 102))) (t.reg 92)) (t.reg 92) = _
    rw [base,nw,wMul,wAdd,delta,wAdd,wAdd]
    congr 1
    simp [SlotsInit.index,Seed.limit,Seed.second,Seed.first]
    omega
  have left : t.reg 178 = word b (SlotsInit.inv false r n) := by
    change Bin.eval .add (t.reg 100) (t.reg 91) = _
    rw [anchor,step,wAdd];rfl
  have right : t.reg 179 = word b (SlotsInit.inv true r n) := by
    change Bin.eval .add (Bin.eval .add (t.reg 178) (t.reg 91)) (t.reg 91) = _
    rw [left,step,wAdd,wAdd]
    congr 1
    simp [SlotsInit.inv,SlotsInit.index];omega
  have count : (Bank.position j).length = j+6 := by
    simp only [Bank.position,List.length_append,AspectGate.power_length,show Bank.move.length=4
      from rfl,List.length_cons,List.length_nil]
    omega
  have used : j+41 = SeedRAM.ColdStart.position.length+((Bank.position j).length+
      Twin.hooks.length) := by
    rw [count];change j+41=24+(j+6+11);omega
  refine ⟨t,?_,mem,⟨anchor,nw,ww,?_,hv.2,?_,?_,?_,?_⟩,left,right⟩
  · rw [used];exact .seq (block_exec _ _) (.seq (block_exec _ _) (block_exec _ _))
  · exact (pr 141 (by decide) (by decide) (by decide) (by decide)).trans arg.low
  · exact (pr 143 (by decide) (by decide) (by decide) (by decide)).trans arg.deficit
  · exact (pr 144 (by decide) (by decide) (by decide) (by decide)).trans arg.top
  · exact (pr 145 (by decide) (by decide) (by decide) (by decide)).trans arg.keys
  · exact (pr 146 (by decide) (by decide) (by decide) (by decide)).trans arg.cut

theorem Present.hooks (H : Present e B s hb g h) (j : ℕ) :
    ∃ t, Exec (prepare j) s (j+41) t ∧ t.mem = s.mem ∧
      SeedRAM.Args t (job r n j) ∧
      t.reg 178 = word b (SlotsInit.inv false r n) ∧
      t.reg 179 = word b (SlotsInit.inv true r n)  :=
  header_hooks H.rows H.cols j

structure Staged (P : Engines e η g h) (ha : D.admissible d) (s : State b)
    (hb : logUnit n ≤ b) (a : ℕ) : Prop where
  cache : Present e (firstBook ha) s hb g h
  args : SeedRAM.Args s (job r n (P.tier a))
  left : s.reg 178 = word b (SlotsInit.inv false r n)
  right : s.reg 179 = word b (SlotsInit.inv true r n)
  raw : Boot.Raw s e D d
  high : ptr (P.tier a+1) n < 2^b

theorem Staged.prior (S : Staged P ha s hb a) :
    P.stop r n + (n+2)^a ≤ ptr (P.tier a) n :=
  P.span a S.cache.space

theorem Staged.fit (S : Staged P ha s hb a) :
    SeedRAM.Fit b (job r n (P.tier a)) ∧ 11 < 2^b ∧
    Emit.queue (ptr (P.tier a) n) r (n+r) + Stage.eventMax r (n+r) < 2^b := by
  have lo : SlotsInit.stop r n ≤ ptr (P.tier a) n :=
    (P.arrays S.cache.space).trans ((Nat.le_add_right _ _).trans S.prior)
  have cap := (P.top a S.cache.space).trans_lt S.high
  have hb' : 0<b := Nat.lt_of_lt_of_le (Nat.succ_pos _) hb
  have hr := ha.1
  refine ⟨?_,?_,cap⟩
  all_goals
    unfold Emit.queue Emit.tape Emit.scratch Stage.eventMax at cap
    simp only [SlotsInit.stop,Seed.limit,Seed.second,Seed.first,Slots.base,Seed.cols] at lo
  · constructor <;> simp [SlotsInit.index,Seed.limit,Seed.second,Seed.first,Slots.base,First.layout,Seed.cols] <;> omega
  · omega

theorem Staged.resident (S : Staged P ha s hb a) :
    Stage.Resident s (SeedRAM.ColdStart.start ha) (SlotsInit.index false r n)
      (First.layout r n).key 0 := by
  refine ⟨?_,(SeedRAM.ColdStart.resident ha S.raw).left⟩
  intro i _
  have hv := (S.cache.image false).fwd (.inl i)
  change s.mem (word b (SlotsInit.index false r n + i.val)) =
    word b (SeedRAM.ColdStart.start ha |>.p.tag (.inr i))
  rw [SeedRAM.ColdStart.tags]
  exact hv

/-- Initializing the support provider can write anywhere above both
leased banks. It need only leave the register interface ready to run. -/
theorem Staged.keep (S : Staged P ha s hb a)
    (mem : ∀ z : Word b, z.val < P.stop r n → t.mem z = s.mem z)
    (reg : ∀ z : Reg, z.val ∈ [100,102,140,141,142,143,144,145,146,178,179] → t.reg z = s.reg z) :
    Staged P ha t hb a := by
  have cap := S.prior
  have hi : ptr (P.tier a) n ≤ ptr (P.tier a+1) n :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have low : Slots.base r n + 10*r ≤ P.stop r n := by
    have hh := P.arrays S.cache.space
    unfold SlotsInit.stop Seed.limit Seed.second Seed.first at hh
    omega
  have fit := low.trans_lt (((Nat.le_add_right _ _).trans (cap.trans hi)).trans_lt S.high)
  refine ⟨S.cache.saved (P:=P) mem,?_,(reg 178 (by decide)).trans S.left,
    (reg 179 (by decide)).trans S.right,
    SeedRAM.ColdStart.retain S.raw fit (fun z hz => mem _ (hz.trans_le low)),S.high⟩
  have hp := S.args
  constructor
  all_goals rw [reg _ (by decide)]
  all_goals first | exact hp.labels | exact hp.rows | exact hp.limit | exact hp.low |
    exact hp.dest | exact hp.deficit | exact hp.top | exact hp.keys | exact hp.cut

variable [DecidableEq F]

theorem Staged.feed (S : Staged P ha s hb a)
    (eg : Engine b (SeedRAM.ColdStart.start ha).q.graph) {k : ℕ}
    (before : eg.lo ≤ ptr (P.tier a) n)
    (image : eg.hold s.mem ([],[]) k)
    (valid : ∀ i : Fin r, eg.ok (.source false ((SeedRAM.ColdStart.start ha).p.tag (.inr i)))) :
    Stage.Feed (SeedRAM.ColdStart.start ha) 0 eg s (SlotsInit.index false r n)
      (First.layout r n).key (ptr (P.tier a) n) k := by
  obtain ⟨fit,width,high⟩ := S.fit
  refine ⟨?_,Stage.boot_tags _ _ _,?_,?_,S.resident,width,before,?_,image,fun _ j _ _ => valid j⟩
  · rw [job_match];exact fit
  · change 2*1+1 < 2^b;omega
  · rw [job_match];exact S.args
  · rw [show (SeedRAM.ColdStart.start ha).q.labels.length = n+r from GX.Solver.length];exact high

def Engines.openCode (P : Engines e η g h) (a d : ℕ) :=
  Cmd.seq (SlotsInit.code e d g h) (prepare (P.tier a))

omit [DecidableEq F] in
theorem Engines.start (P : Engines e η g h) (a d : ℕ) :
    let y := compile (P.openCode a d)
    ∃ cw : ℕ, 0 < cw ∧ ∀ {r n b : ℕ} {D : Problem F r n} (ha : D.admissible d),
      wordBits cw n ≤ b →
      legalCode b y ∧ (inputWords e D).length < 2^b ∧
      (∀ v ∈ inputWords e D, v < 2^b) ∧ P.Fits n b ∧
      ∃ (hb : logUnit n ≤ b) (t : State b) (k : ℕ),
        Exec (P.openCode a d) (Contract.initial (inputWords e D)) k t ∧
        RAM.run y (k+1) (word b 0) (Contract.initial (inputWords e D)) = some t ∧
        k+1 ≤ (dualBill q d g h+142+P.tier a+41)*(r*n) ∧
        Staged P ha t hb a := by
  intro y
  have ex := SlotsInit.compiled e d g (P.lease false) P.min
  rw [←P.next] at ex
  obtain ⟨cw,hc,H⟩ := ex
  let f := Cold.factor y q d (P.tier a+1)
  let tot := cw+f+P.cw false+P.cw true
  refine ⟨tot,by unfold tot;omega,?_⟩
  intro r n b D ha hw
  have up (c : ℕ) (h : c ≤ tot) : wordBits c n ≤ b :=
    (Nat.mul_le_mul_right _ h).trans hw
  have fits : P.Fits n b := by
    intro x;apply up;unfold tot;cases x <;> omega
  have up' := up f (by unfold tot;omega)
  obtain ⟨_,len,values,_,_,hb,v,k,hv,_,hk,V⟩ := H ha (up cw (by unfold tot;omega))
  obtain ⟨legal,_,hs,_,_⟩ := Cold.uniform e D y d (P.tier a+1) ha.2.1 ha.2.2.1
  have hlegal := DriveWidth.legal_up up' legal
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) up'
  have big : ptr (P.tier a+1) n < 2^b := ((Nat.le_add_left _ _).trans_lt hs).trans_le cap
  have space := P.space ha.1 ha.2.1
  have present := cold V space
  obtain ⟨t,go,mem,arg,left,right⟩ := present.hooks (P.tier a)
  have run : Exec (P.openCode a d) (Contract.initial (inputWords e D)) (k+(P.tier a+41)) t :=
    .seq hv go
  have span : (P.openCode a d).span < 2^b := by
    have hm := hlegal.1
    unfold y at hm
    rw [compile_length] at hm
    exact Nat.lt_of_succ_lt hm
  have fresh : Boot.Raw t e D d := by
    have low : Slots.base r n+10*r ≤ SlotsInit.stop r n := by
      unfold SlotsInit.stop Seed.limit Seed.second Seed.first;omega
    have high : ptr (P.tier a) n ≤ ptr (P.tier a+1) n :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have fit := ((P.arrays space).trans ((Nat.le_add_right _ _).trans (P.span a space))).trans high
    exact SeedRAM.ColdStart.retain V.1.boot.raw ((low.trans fit).trans_lt big)
      (fun z _ => congrFun mem z)
  refine ⟨hlegal,len,values,fits,hb,t,_,run,run.run_compile span,?_,present.mem mem,
    arg,left,right,fresh,big⟩
  have pos := Nat.mul_pos ha.1 (ha.1.trans_le ha.2.1)
  have small := Nat.le_mul_of_pos_right (P.tier a+41) pos
  rw [show dualBill q d g h+142+P.tier a+41 = dualBill q d g h+142+(P.tier a+41)
      by omega,Nat.add_mul]
  omega

end WMI.PivotCache.Twin

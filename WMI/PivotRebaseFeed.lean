import WMI.PivotRebaseEntry

/-!
# Seed and engine interface on every digit

Both first and later digits invoke the same prepared controller with
the initial fresh-singleton priority one. No post-search transcript or
list of pivot choices is required in the support-provider interface.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.GX WMI.GX.Net.Priority WMI.Search WMI.Search.Emit
variable {F : Type} [Field F] {b q r n g h d i k y : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}

abbrev initial (m : Match a d (i+1)) := boot (round m) Solver.cover 0

theorem Armed.priority (H : Armed P ha hb y m s) (C : Config P n b) (j : Fin r) :
    (s.mem (word b (Slots.base r n+8*j.val+1))).val=1 := by
  cases H.scalar with
  | cold R => exact (R.slots _ j.isLt).left.priority
  | warm R hf =>
    have hs := (Seed.space ha.1 (C.low ha).2).1
    have h₀ : Slots.base r n+8*j.val+1 < Slots.base r n+10*r := by omega
    rw [hf _ (by rw [word_exact (h₀.trans hs)];exact h₀)]
    have h₁ := (R.keys (.inr j)).1.priority
    rw [show (First.layout r n).key+8*Boot.idx (.inr j : (Fin n ⊕ Fin r) ⊕ Fin r)=
      Slots.base r n+8*j.val by simp only [First.layout,Slots.base,Boot.idx];omega] at h₁
    exact h₁

theorem Armed.resident (H : Armed P ha hb y m s) (C : Config P n b) :
    Stage.Resident s (initial m) (SlotsInit.index false r n) (First.layout r n).key 0 := by
  constructor
  · intro i _
    have hv := (H.cache.image false).fwd (.inl i)
    change s.mem (word b (SlotsInit.index false r n+i.val))=
      word b ((initial m).p.tag (.inr i))
    rw [(Rebase.aligned ha m).tags]
    exact hv
  · intro i k _ hi
    change (Sum.inr i : Solver.Ground n r ⊕ Fin r) = .inr k at hi
    obtain rfl := Sum.inr.inj hi
    change s.mem (word b ((First.layout r n).key + 8*((Solver.labels n r).length+i.val)+1)) =
      word b 1
    rw [Solver.length,show (First.layout r n).key+8*(n+r+i.val)=Slots.base r n + 8*i.val by
        simp only [First.layout,Slots.base];omega]
    exact (word_round _).symm.trans (congrArg (word b) (H.priority C i))

theorem Armed.fit (H : Armed P ha hb y m s) (high : ptr (P.tier y+1) n < 2^b) :
    SeedRAM.Fit b (job r n (P.tier y)) ∧ 11 < 2^b ∧
    Emit.queue (ptr (P.tier y) n) r (n+r) + Stage.eventMax r (n+r) < 2^b := by
  have lo : SlotsInit.stop r n ≤ ptr (P.tier y) n :=
    (P.arrays H.cache.space).trans ((Nat.le_add_right _ _).trans (P.span y H.cache.space))
  have cap := (P.top y H.cache.space).trans_lt high
  have hb' : 0<b := Nat.lt_of_lt_of_le (Nat.succ_pos _) hb
  have hr := ha.1
  refine ⟨?_,?_,cap⟩
  all_goals
    unfold Emit.queue Emit.tape Emit.scratch Stage.eventMax at cap
    simp only [SlotsInit.stop,Seed.limit,Seed.second,Seed.first,Slots.base,Seed.cols] at lo
  · constructor <;> simp [SlotsInit.index,Seed.limit,Seed.second,Seed.first,Slots.base,First.layout,Seed.cols] <;> omega
  · omega

theorem Armed.stay (H : Armed P ha hb y m s) (C : Config P n b)
    (mem : ∀ z : Word b, z.val ≤ P.cell n → t.mem z = s.mem z)
    (reg : ∀ z : Reg, z.val ∈ [100,102,140,141,142,143,144,145,146,178,179] → t.reg z = s.reg z) :
    Armed P ha hb y m t := by
  have stop := (P.region 0 H.cache.space).1
  have mid := (C.low ha).1.trans stop
  have low : Low s t r n := fun z hz => mem z (hz.le.trans mid)
  refine ⟨H.cache.saved (P:=P) (fun z hz => mem z (hz.le.trans stop)),?_,?_,?_,
    (reg 178 (by decide)).trans H.left, (reg 179 (by decide)).trans H.right⟩
  · cases H.scalar with
    | cold R => exact .cold (SeedRAM.ColdStart.retain R (Seed.space ha.1 (C.low ha).2).1 low)
    | warm R hf => exact .warm R (fun z hz => (low z hz).trans (hf z hz))
  · exact (mem (word b (P.cell n)) (word_exact C.fit).le).trans H.digit
  · have hp := H.args
    constructor
    all_goals rw [reg _ (by decide)]
    all_goals first | exact hp.labels | exact hp.rows | exact hp.limit | exact hp.low |
      exact hp.dest | exact hp.deficit | exact hp.top | exact hp.keys | exact hp.cut

variable [DecidableEq F]

theorem Armed.feed (H : Armed P ha hb y m s) (C : Config P n b)
    (high : ptr (P.tier y+1) n < 2^b)
    (eg : Engine b (initial m).q.graph)
    (before : eg.lo ≤ ptr (P.tier y) n)
    (image : eg.hold s.mem ([],[]) k)
    (valid : ∀ j : Fin r, eg.ok (.source false ((initial m).p.tag (.inr j)))) :
    Stage.Feed (initial m) 0 eg s (SlotsInit.index false r n)
      (First.layout r n).key (ptr (P.tier y) n) k := by
  obtain ⟨fit,width,cap⟩ := H.fit high
  have hlen : (initial m).q.labels.length = n+r := Solver.length
  have hdef : (initial m).state.deficit = r := (round m).initial_deficit
  have eq : (initial m).seedJob (SlotsInit.index false r n) (First.layout r n).key
      (ptr (P.tier y) n) 0 = job r n (P.tier y) := by
    rw [Stage.seedJob,hlen,hdef];rfl
  refine ⟨?_,Stage.boot_tags _ _ _,?_,?_,H.resident C,width,before,?_,image,fun _ j _ _ => valid j⟩
  · rw [eq];exact fit
  · change 2*1+1 < 2^b;omega
  · rw [eq];exact H.args
  · rw [hlen];exact cap

end WMI.PivotCache.Rebase

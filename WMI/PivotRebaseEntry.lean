import WMI.PivotRebaseDetect

/-!
# A uniform fresh/warm entry for the scale kernel

The branch test uses only the unchanged dimension header, the dummy
encoded objective, and the saved counter. The proof keeps the full
scalar Double image below the matrix scratch, both bank images above,
and the actual counter value at the next lease boundary.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Packed.Walk WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
variable {F : Type} [Field F] {b q r n g h d i k y : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {ha : a.admissible d} {m : Match a d (i+1)}

structure Config (P : Engines e η g h) (n b : ℕ) : Prop where
  bits : 1<b
  alphabet : q≤b
  fit : P.cell n<2^b
  left : Depth e g n b
  right : Depth e h n b

theorem Config.low (C : Config P n b) (ha : a.admissible d) :
    Slots.base r n+10*r ≤ P.stop r n ∧ limit r n < 2^b := by
  have sp := P.space ha.1 ha.2.1
  have hs := P.arrays sp
  have stop := hs.trans_lt ((P.region 0 sp).1.trans_lt C.fit)
  unfold SlotsInit.stop at hs stop
  unfold limit second first at hs stop ⊢
  omega

abbrev Low (s t : State b) (r n : ℕ) :=
  ∀ z : Word b, z.val < Slots.base r n+10*r → t.mem z=s.mem z

inductive ScalarStart (e : F ≃ Fin q) (ha : a.admissible d) :
    {i : ℕ} → Match a d (i+1) → State b → Prop
  | cold {s : State b} (raw : Boot.Raw s e a d) :
    ScalarStart e ha (i:=(First.top r n d).log2) (Trace.start ha) s
  | warm {i : ℕ} {u v s : State b} {m : Match a d (i+1)}
    (fresh : Link.Fresh u v m) (same : Low v s r n) : ScalarStart e ha m s

inductive Incoming (P : Engines e η g h) (ha : a.admissible d) (hb : logUnit n ≤ b) :
    {i : ℕ} → Match a d (i+1) → State b → Prop
  | cold {s : State b} (raw : Boot.Raw s e a d) :
    Incoming P ha hb (i:=(First.top r n d).log2) (Trace.start ha) s
  | warm {i : ℕ} {u s : State b} {m : Match a d (i+1)}
    (fresh : Link.Fresh u s m) (present : Present e (book m) s hb g h)
    (lower : i < (First.top r n d).log2)
    (head : Detect.Head s r n d) : Incoming P ha hb m s

def Outgoing (_P : Engines e η g h) (hb : logUnit n ≤ b)
    {i : ℕ} (m : Match a d i) (mem : Word b → Word b) :=
  i≤(First.top r n d).log2 ∧ ∃ s, s.mem=mem ∧ Present e (book m) s hb g h

theorem restart (C : Config P n b) (ha : a.admissible d) (O : Outgoing P hb m s.mem)
    (R : Link.Fresh (execute Counter.tick s) t m) : Incoming P ha hb m t := by
  obtain ⟨hi,v,eq,V⟩ := O
  have U : Present e (book m) s hb g h := V.mem eq.symm
  have full := C.low ha
  have fit := (Seed.space ha.1 full.2).2.2.2
  have header := Detect.reset R ha.1 U.rows U.cols fit
  have lo : Slots.base r n+10*r≤limit r n := by unfold limit second first;omega
  have keep (a : Word b) (h : limit r n ≤ a.val) : t.mem a=s.mem a :=
    R.raw.frame a (Or.inr (lo.trans h))
  have T : Present e (book m) t hb g h := U.frame
    ⟨header.rows.trans U.rows.symm,header.cols.trans (Eq.symm U.cols)⟩
    (fun a ha _ => keep a ha)
    (fun x a ha _ => keep a ((Nat.le_add_right _ _).trans ((U.space.low x).trans ha)))
  exact .warm R T hi header

theorem Incoming.index (I : Incoming P ha hb m s) (C : Config P n b) :
    i≤(First.top r n d).log2 ∧ Detect.Head s r n d := by
  cases I with
  | cold R => exact ⟨le_rfl,Detect.of_raw R ha.1 (Seed.space ha.1 (C.low ha).2).2.2.2⟩
  | warm _ _ hi H => exact ⟨hi.le,H⟩

def selector (P : Engines e η g h) :=
  Cmd.seq (Detect.code P.reserve) (.branch 188 (bootCode e g h) .skip)

theorem choose (C : Config P n b) (I : Incoming P ha hb m s)
    (parked : Spill.Parked v P.reserve n (word b i))
    (fr : ∀ z : Word b, z.val ≠ P.cell n → v.mem z=s.mem z) :
    ∃ t k, Exec (selector P) v k t ∧
      k ≤ Detect.steps r n d P.reserve+2+setupRate q g h*(r*n) ∧
      Present e (book m) t hb g h ∧ ScalarStart e ha m t ∧
      Spill.Parked t P.reserve n (word b i) := by
  have sp := P.space ha.1 ha.2.1
  have hi := (P.region 0 sp).1
  have mid := (C.low ha).1
  have slots := (Seed.space ha.1 (C.low ha).2).1
  have prior : Low s v r n := fun z hz => fr z (ne_of_lt ((hz.trans_le mid).trans_le hi))
  obtain ⟨hi',head⟩ := I.index C
  obtain ⟨u,hv,mem,bit⟩ := Detect.check (head.keep prior ha.1 slots) C.bits parked hi'
  have hu : Low s u r n := fun z hz => (congrFun mem z).trans (prior z hz)
  have GU : Spill.Parked u P.reserve n (word b i) := (congrFun mem _).trans parked
  cases I with
  | cold R =>
    have raw := Search.SeedRAM.ColdStart.retain R slots hu
    obtain ⟨t,k,ht,hk,A,save⟩ := warmup ha raw C.left C.right hb C.fit
      (C.alphabet.trans Nat.lt_two_pow_self.le)
    have test : u.reg 188≠word b 0 := by
      rw [bit,ite_eq_left rfl]
      exact wNonzero (C.bits.trans Nat.lt_two_pow_self) Nat.one_pos
    have low : Slots.base r n+10*r≤first r n := by unfold first;omega
    refine ⟨t,_,.seq hv (.yes test ht),by omega,A,
      .cold (Search.SeedRAM.ColdStart.retain raw slots
        (fun z hz => save z (Or.inl (hz.trans_le low)))),?_⟩
    exact (save (word b (P.cell n)) (Or.inr (by rw [word_exact C.fit];exact hi))).trans GU
  | warm R H lt _ =>
    have test : u.reg 188=word b 0 := by rw [bit,ite_eq_right (Ne.symm (ne_of_lt lt))]
    have U : Present e (book _) u hb g h := H.saved (P:=P)
      (fun z hz => (congrFun mem z).trans (fr z (ne_of_lt (hz.trans_le hi))))
    exact ⟨u,_,.seq hv (.no test .skip),by omega,U,.warm R hu,GU⟩

open WMI.Search

theorem ScalarStart.mem (H : ScalarStart e ha m s) (hf : Slots.base r n+10*r < 2^b) (same : t.mem=s.mem) :
    ScalarStart e ha m t := by
  cases H with
  | cold R =>
    exact .cold (SeedRAM.ColdStart.retain R hf (fun z _ => congrFun same z))
  | warm R h => exact .warm R (fun z hz => (congrFun same z).trans (h z hz))

structure Armed (P : Engines e η g h) (ha : a.admissible d) (hb : logUnit n≤b)
    (y : ℕ) {i : ℕ} (m : Match a d (i+1)) (t : State b) : Prop where
  cache : Present e (book m) t hb g h
  scalar : ScalarStart e ha m t
  digit : Spill.Parked t P.reserve n (word b i)
  args : SeedRAM.Args t (job r n (P.tier y))
  left : t.reg 178 = word b (SlotsInit.inv false r n)
  right : t.reg 179 = word b (SlotsInit.inv true r n)

def entrance (P : Engines e η g h) (y : ℕ) :=
  Cmd.seq (selector P) (Twin.prepare (P.tier y))
def rate (P : Engines e η g h) (d y : ℕ) :=
  16*(d+3)+66+P.reserve+P.tier y+setupRate q g h

theorem enter (C : Config P n b) (I : Incoming P ha hb m s)
    (parked : Spill.Parked v P.reserve n (word b i))
    (fr : ∀ z : Word b, z.val ≠ P.cell n → v.mem z=s.mem z) (y : ℕ) :
    ∃ t k, Exec (entrance P y) v k t ∧ k ≤ rate P d y*(r*n) ∧ Armed P ha hb y m t := by
  obtain ⟨u,j,hj,hk,U,A,save⟩ := choose C I parked fr
  obtain ⟨t,ht,mem,arg,l,z⟩ := U.hooks (P.tier y)
  refine ⟨t,_,.seq hj ht,?_,U.mem mem,A.mem (Seed.space ha.1 (C.low ha).2).1 mem,(congrFun mem _).trans save,arg,l,z⟩
  have hr := ha.1
  have hn := ha.2.1
  have nr : n ≤ r*n := by simpa using Nat.mul_le_mul_right n hr
  have hlog : logUnit n ≤ 4*(r*n) := by
    have := Nat.log2_le_self (n+2)
    unfold logUnit;omega
  have size : (First.top r n d).log2+1 ≤ (d+3)*(4*(r*n)) :=
    (lengthBits_le hn).trans (Nat.mul_le_mul_left _ hlog)
  have add := Nat.le_mul_of_pos_right (66+P.reserve+P.tier y) (Nat.mul_pos hr (hr.trans_le hn))
  unfold Detect.steps at hk
  unfold rate
  linarith only [size,add,hk]

end WMI.PivotCache.Rebase

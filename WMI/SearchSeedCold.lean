import WMI.SearchSeedBridge
import WMI.CostBoot
import WMI.GXSolver

/-!
# Cold input to the initial active seed tape

A fixed call sequence from the raw matrix/weight input to the very first
live epoch. Pointers, headers, deficit, cursor and initial priority are
all computed in the program. No seed list or pre-initialized register is
supplied. The resulting image still contains the entire initial digit.
-/
namespace WMI.Search.SeedRAM.ColdStart
open WMI.RAM WMI.GX.Net.Priority WMI.Cost WMI.Cold WMI.Contract

variable {F : Type} {q b r n d : ℕ} {a : Problem F r n} {s t : State b}

def job (r n : ℕ) : Job :=
  ⟨Slots.base r n+8*r,(First.layout r n).key,Slots.base r n+10*r,r,n+r,0,0,r,1⟩

def position : List Op :=
  [.lit 150 0, .lit 144 1, .load 102 150, .load 151 144, .alu .add 140 151 102,
   .mov 141 150, .mov 146 150, .mov 143 102, .lit 152 2, .alu .add 153 152 151,
   .alu .mul 154 102 151, .alu .add 153 153 154, .alu .add 153 153 154,
   .alu .add 145 153 140, .alu .add 145 145 140, .alu .add 145 145 140,
   .lit 154 11, .alu .mul 155 154 140, .alu .add 155 153 155, .lit 157 8,
   .alu .mul 156 157 102, .alu .add 100 155 156, .alu .add 142 100 102, .alu .add 142 142 102]

def prepare : Cmd := .seq (block position) SeedRAM.code

def code (d : ℕ) : Cmd := .seq (Boot.code d) prepare

private theorem add (x y : ℕ) :
    Bin.eval .add (word b x) (word b y) = word b (x+y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.add_mod]

private theorem mul (x y : ℕ) :
    Bin.eval .mul (word b x) (word b y) = word b (x*y) := by
  apply Fin.ext
  simp only [Bin.eval, word_val, ← Nat.mul_mod]

theorem place (h₀ : s.mem (word b 0) = word b r) (h₁ : s.mem (word b 1) = word b n) :
    Args (execute position s) (job r n) := by
  let t := execute position s
  have hm : t.reg 140 = word b (n+r) := by
    change Bin.eval .add (s.mem (word b 1)) (s.mem (word b 0)) = _
    rw [h₁,h₀,add]
  have ha : Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1)) = word b (r*n) := by
    rw [h₁,h₀,mul]
  have hs : t.reg 153 = word b (scratch r n) := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (word b 2) (s.mem (word b 1)))
        (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))))
        (Bin.eval .mul (s.mem (word b 0)) (s.mem (word b 1))) = _
    rw [ha,h₁,add,add,add]; rfl
  have hk : t.reg 145 = word b (First.layout r n).key := by
    change Bin.eval .add (Bin.eval .add (Bin.eval .add (t.reg 153) (t.reg 140))
      (t.reg 140)) (t.reg 140) = _
    rw [hs,hm,add,add,add]; rfl
  have hp : t.reg 155 = word b (Slots.base r n) := by
    change Bin.eval .add (t.reg 153) (Bin.eval .mul (word b 11) (t.reg 140)) = _
    rw [hm,hs,mul,add]; rfl
  have hy : t.reg 100 = word b (Slots.base r n+8*r) := by
    change Bin.eval .add (t.reg 155) (Bin.eval .mul (word b 8) (s.mem (word b 0))) = _
    rw [h₀,hp,mul,add]
  refine ⟨hy,h₀,hm,rfl,?_,h₀,rfl,hk,rfl⟩
  change Bin.eval .add (Bin.eval .add (t.reg 100) (s.mem (word b 0))) (s.mem (word b 0)) =
    word b (Slots.base r n+10*r)
  rw [hy,h₀,add,add]
  congr 1
  omega

theorem room (hr : 0<r) (hn : r ≤ n) (hs : scratch r n+(n+2)^(d+6) < 2^b) :
    Slots.base r n + 13*r < 2^b := by
  have h1 : n+r ≤ (n+2)^2 := by nlinarith
  have h2 : 24 ≤ (n+2)^4 := (by decide : 24 ≤ 3^4).trans (Nat.pow_le_pow_left (by omega) _)
  have h3 := Nat.mul_le_mul h2 h1
  rw [← Nat.pow_add] at h3
  have h4 := h3.trans (Nat.pow_le_pow_right (by omega) (by omega : 4+2 ≤ d+6))
  unfold Slots.base
  omega

theorem fit (hr : 0<r) (hs : Slots.base r n + 13*r < 2^b) : Fit b (job r n) := by
  constructor <;> simp only [job,First.layout,Slots.base] at * <;> omega

theorem retain {e : F → Fin q} (raw : Boot.Raw s e a d)
    (hs : Slots.base r n+10*r < 2^b)
    (f : ∀ z : Word b, z.val < Slots.base r n+10*r → t.mem z = s.mem z) :
    Boot.Raw t e a d := by
  have stay (x : ℕ) (hx : x < Slots.base r n+10*r) :
      t.mem (word b x) = s.mem (word b x) := f _ (by rw [word_exact (hx.trans hs)];exact hx)
  have keyRec (p : ℕ) (x : Adjust.Entry) (hp : p+3 < Slots.base r n+10*r)
      (hx : Adjust.At s p x) : Adjust.At t p x := by
    constructor <;> rw [stay _ (by omega)]
    · exact hx.price
    · exact hx.priority
    · exact hx.distance
    · exact hx.edited
  have ordinary := fun j (hj : j < n+r) =>
    Boot.keep (raw.ordinary j hj) hs (fun z hz => f z (by omega)) hj
  have slot (i : ℕ) (hi : i<r) : Slots.Slot t r n i := by
    have old := raw.slots i hi
    refine ⟨?_,?_,keyRec _ _ (by omega) old.left,keyRec _ _ (by omega) old.right⟩
    · rw [stay _ (by omega)]
      exact old.lhs
    · rw [stay _ (by omega)]
      exact old.rhs
  refine ⟨fun z hz => (f z (by unfold Slots.base;omega)).trans (raw.frame z hz),?_,ordinary,slot,?_⟩
  · intro j hj
    rw [stay _ (by unfold Slots.base;omega)]
    exact raw.obj j hj
  · apply Slots.append_tape (Double.tape ordinary (Nat.zero_add _))
    rw [Double.endpoints_length,
      show (First.layout r n).key+8*0+4*(2*(n+r)) = Slots.base r n+8*0 by
        simp only [First.layout,Slots.base]; omega]
    exact Slots.tape slot (Nat.zero_add _)

variable [Field F]

noncomputable def start (ha : a.admissible d) := boot (Boot.first ha) GX.Solver.cover 0

theorem tags (ha : a.admissible d) (u : (Fin n ⊕ Fin r) ⊕ Fin r) :
    (start ha).p.tag u = Boot.idx u := by
  cases u with
  | inr i =>
    change (GX.Solver.labels n r).length + i.val = n+r+i.val
    rw [GX.Solver.length]
  | inl e =>
    let : BEq (Fin n ⊕ Fin r) := instBEqOfDecidableEq
    change (GX.Solver.labels n r).idxOf e = Prepare.idx e
    cases e with
    | inl i =>
      have ha : (.inl i : Fin n ⊕ Fin r) ∈ (List.finRange n).map Sum.inl := by simp
      rw [GX.Solver.labels,List.idxOf_append_of_mem ha]
      have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      rw [List.getElem_map,List.getElem_finRange] at h
      exact congrArg Fin.val (Sum.inl.inj h)
    | inr i =>
      have ha : (.inr i : Fin n ⊕ Fin r) ∈ (List.finRange r).map Sum.inr := by simp
      rw [GX.Solver.labels,List.idxOf_append_of_notMem (by simp),List.length_map,
        List.length_finRange]
      have h := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
      rw [List.getElem_map,List.getElem_finRange] at h
      exact congrArg (n+·) (congrArg Fin.val (Sum.inr.inj h))

theorem job_eq (ha : a.admissible d) :
    (start ha).seedJob (Slots.base r n+8*r) (First.layout r n).key (Slots.base r n+10*r) 0 =
      job r n := by
  have hlen : (start ha).q.labels.length = n+r := GX.Solver.length
  have hdef : (start ha).state.deficit = r := (Boot.first ha).initial_deficit
  rw [Stage.seedJob,hlen,hdef];rfl

theorem resident (ha : a.admissible d) {e : F → Fin q} (raw : Boot.Raw s e a d) :
    Stage.Resident (execute position s) (start ha) (Slots.base r n+8*r) (First.layout r n).key 0 := by
  constructor
  · intro i _
    change s.mem (word b (Slots.base r n+8*r+i.val)) = word b ((GX.Solver.labels n r).length+i.val)
    rw [GX.Solver.length,← (raw.slots i.val i.isLt).lhs,word_round]
  · intro i k _ hi
    change (Sum.inr i : GX.Solver.Ground n r ⊕ Fin r) = .inr k at hi
    obtain rfl := Sum.inr.inj hi
    change s.mem (word b ((First.layout r n).key + 8*((GX.Solver.labels n r).length+i.val)+1)) =
      word b 1
    rw [GX.Solver.length,show (First.layout r n).key+8*(n+r+i.val)=Slots.base r n + 8*i.val by
        simp only [First.layout,Slots.base];omega]
    have ht : (s.mem (word b (Slots.base r n+8*i.val+1))).val = 1 :=
      (raw.slots i.val i.isLt).left.priority
    exact (word_round _).symm.trans (congrArg (word b) ht)

variable [DecidableEq F]

theorem execution (e : F → Fin q) (ha : a.admissible d)
    (hs : scratch r n+(n+2)^(d+6) < 2^b) (hv : ∀ x ∈ inputWords e a, x < 2^b) :
    ∃ t k, Exec (code d) (Contract.initial (b:=b) (inputWords e a)) k t ∧
      k + 1 ≤ (17*d + 308)*n ∧ Boot.Raw t e a d ∧
      (t.reg 152).val = ((start ha).liveEntry 0).seeds.length ∧
      Tape t (Slots.base r n+10*r) ((start ha).liveEntry 0).seeds ∧
      (t.reg 160).val = (start ha).q.liveTop 0 := by
  have hr := ha.1
  have hn := ha.2.1
  have cap := room hr hn hs
  obtain ⟨s,he,raw⟩ := Boot.execution e hr hn ha.2.2.1 hs hv
  have hheader : 1 < scratch r n := by unfold scratch Cold.right Cold.left; omega
  have h₀ : s.mem (word b 0) = word b r := by
    rw [raw.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 0 < 2^b),(header e a).1]
    rfl
  have h₁ : s.mem (word b 1) = word b n := by
    rw [raw.frame _ (by rw [word_exact (by omega)]; omega)]
    simp only [Contract.initial,State.start,word_exact (by omega : 1 < 2^b),(header e a).2]
    rfl
  have arg := place h₀ h₁
  have limit := fit hr cap
  rw [← job_eq ha] at arg limit
  have ht : (start ha).NormalTags := Stage.boot_tags _ _ _
  have hw : 2*(start ha).q.top+1 < 2^b := by change 2*1+1 < 2^b; omega
  obtain ⟨t,k,hex,hk,hout,htop⟩ :=
    Stage.seed_execution limit ht hw arg (resident ha raw)
  rw [job_eq ha] at hout
  have keep := retain raw (by omega) (t:=t)
    (fun z hz => hout.frame z (Or.inl hz))
  refine ⟨t,_,.seq he (.seq (block_exec _ _) hex),?_,keep,hout.count,hout.records,htop⟩
  have bound := Boot.clocks_bound hr hn d
  have hl : position.length = 24 := rfl
  rw [hl]
  rw [Nat.add_mul] at bound ⊢
  omega

/-- One compiled program, starting on the raw input. The semantic live
entry here is the same one used by the charged recursive search. -/
theorem from_input (e : F → Fin q) (ha : a.admissible d) :
    let p := compile (code d)
    let b := wordBits (factor p q d (d+6)) n
    let data := inputWords e a
    let z := start ha
    legalCode b p ∧ data.length < 2^b ∧ (∀ v ∈ data, v < 2^b) ∧
    ∃ (t : State b) (k : ℕ), run p k (word b 0) (Contract.initial data) = some t ∧
      k ≤ (17*d+308)*n ∧ Boot.Image t e a d (Boot.first ha) ∧
      (t.reg 152).val = (z.liveEntry 0).seeds.length ∧
      Tape t (Slots.base r n+10*r) (z.liveEntry 0).seeds ∧
      (t.reg 160).val = z.q.liveTop 0 := by
  intro p b data z
  obtain ⟨legal,len,space,value,hq⟩ := uniform e a p d (d+6) ha.2.1 ha.2.2.1
  obtain ⟨t,k,he,hk,h,count,records,top⟩ := execution e ha space value
  have hspan : (code d).span < 2^b := by
    have hl := legal.1
    unfold p at hl
    rw [compile_length] at hl
    exact Nat.lt_of_succ_lt hl
  have hs := (Nat.le_add_right _ _).trans_lt space
  refine ⟨legal,?_,value,t,k+1,he.run_compile hspan,hk,Boot.image ha h hs hq.le,
    count,records,top⟩
  rw [show data.length = scratch r n from len]
  exact hs

end WMI.Search.SeedRAM.ColdStart


import WMI.StepTransposeRows

/-! # A uniform dyadic square transpose on the scalar Word-RAM

One tile has L=2^H rows, each with L active bits. The bit planes run
independently, using the same width-independent program and a caller-owned
base/stride. Each round exchanges the next row and column bits. -/
namespace WMI.StepTranspose
open WMI.RAM WMI.Packed WMI.Packed.Walk

variable {b H h L base stride : ℕ} {s t : State b}

def splice (h r j : ℕ) := 2^h*(r/2^h)+j%2^h

theorem splice_bit (h r j k : ℕ) :
    (splice h r j).testBit k = if k<h then j.testBit k else r.testBit k := by
  unfold splice
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos h)),
    Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases p : k<h
  · simp [p]
  · rw [ite_eq_right p,ite_eq_right p,Nat.sub_add_cancel (by omega)]

theorem splice_zero (r j : ℕ) : splice 0 r j = r := by simp [splice,Nat.mod_one]

theorem splice_all {h r j : ℕ} (hr : r<2^h) (hj : j<2^h) : splice h r j = j := by
  simp [splice,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hj]

def perm (h r j : ℕ) := if r.testBit h=j.testBit h then r else toggle h r

theorem perm_lt {h H r j : ℕ} (hr : r<2^H) (hh : h<H) : perm h r j < 2^H := by
  unfold perm; split <;> first | exact hr | exact toggle_lt hr hh

theorem perm_bit_ne (h r j k : ℕ) (ne : k≠h) : (perm h r j).testBit k = r.testBit k := by
  unfold perm
  split
  · rfl
  · rw [toggle_bit]
    simp [Ne.symm ne]

theorem perm_bit_eq (h r j : ℕ) : (perm h r j).testBit h = j.testBit h := by
  unfold perm
  cases r0 : r.testBit h <;> cases j0 : j.testBit h <;> simp [toggle_diff,r0]

theorem splice_step (h r j : ℕ) :
    splice h (perm h r j) (perm h j r) = splice (h+1) r j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [splice_bit,splice_bit]
  rcases lt_trichotomy k h with lt|rfl|gt
  · rw [ite_eq_left lt,ite_eq_left (by omega),perm_bit_ne _ _ _ _ (by omega)]
  · rw [ite_eq_right (Nat.lt_irrefl _),ite_eq_left (Nat.lt_succ_self _),perm_bit_eq]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),perm_bit_ne _ _ _ _ (by omega)]

theorem read_stage (s : State b) (base stride h r j : ℕ) :
    stageValue s base stride h r j = read s base stride (perm h r j) (perm h j r) := by
  unfold stageValue perm
  by_cases e : r.testBit h=j.testBit h
  · simp only [ite_eq_left e,ite_eq_left e.symm]
  · simp only [ite_eq_right e,ite_eq_right (Ne.symm e)]

def LayoutView (o t : State b) (base stride L h : ℕ) : Prop :=
  ∀ r<L, ∀ j<L, read t base stride r j = read o base stride (splice h r j) (splice h j r)

theorem layout_step {o : State b} (hh : h<H)
    (P : LayoutView o s base stride (2^H) h) (N : StageView s t base stride (2^H) h) :
    LayoutView o t base stride (2^H) (h+1) := by
  intro r hr j hj
  rw [N r hr j hj,read_stage,P _ (perm_lt hr hh) _ (perm_lt hj hh),splice_step,splice_step]

def tileBegin : List Op := [.lit 44 1,.lit 46 1,.lit 56 0]
def tileAdvance : List Op := [.alu .add 44 44 44,.alu .sub 43 43 46]
def tileStages : Cmd := .loop 43 (.seq stage (block tileAdvance))
def tile : Cmd := .seq (block tileBegin) tileStages

structure TileArgs (s : State b) (base stride H : ℕ) : Prop where
  base : s.reg 40=word b base
  stride : s.reg 41=word b stride
  size : s.reg 42=word b (2^H)
  depth : s.reg 43=word b H

def Transposed (o t : State b) (base stride L : ℕ) : Prop :=
  ∀ r<L, ∀ j<L, read t base stride r j = read o base stride j r

theorem tileStages_exec {o : State b} {k : ℕ}
    (R : TileRoom b base stride (2^H)) (dim : h+k=H)
    (B : s.reg 40=word b base) (S : s.reg 41=word b stride) (D : s.reg 42=word b (2^H))
    (K : s.reg 43=word b k) (A : Signals s h)
    (P : LayoutView o s base stride (2^H) h) :
    ∃ t ticks, Exec tileStages s ticks t ∧ ticks≤1+(11+29*(2^H))*k ∧
      Transposed o t base stride (2^H) ∧ TileFrame s t base stride (2^H) := by
  induction k generalizing h s with
  | zero =>
    refine ⟨s,1,.stop K,by simp,?_,fun _ _ => rfl⟩
    intro r hr j hj
    have eq : h=H := by omega
    subst h
    rw [P r hr j hj, splice_all hr hj, splice_all hj hr]
  | succ k ih =>
    have hh : h<H := by omega
    obtain ⟨u,n,run,charge,view,frame⟩ := stage_exec R hh B S D A
    let v := execute tileAdvance u
    have keep (z : Reg) (g : z.val<45 ∨ z=46 ∨ 55<z.val) :=
      Rows.saved run z (stage_saves z g)
    have hb : b < 2^b := Nat.lt_two_pow_self
    have hw : H ≤ 2^H := Nat.le_of_lt Nat.lt_two_pow_self
    have ck : k+1<2^b := (show k+1≤H by omega).trans_lt (hw.trans_lt (R.lanes.trans_lt hb))
    have A' : Signals v (h+1) := by
      refine ⟨?_,(keep 46 (by decide)).trans A.one,(keep 56 (by decide)).trans A.zero⟩
      change Bin.eval .add (u.reg 44) (u.reg 44) = _
      rw [keep 44 (by decide),A.dyad,wAdd,Nat.pow_succ,Nat.mul_two]
    have K' : v.reg 43=word b k := by
      change Bin.eval .sub (u.reg 43) (u.reg 46) = _
      rw [keep 43 (by decide),keep 46 (by decide),K,A.one,wSub ck (by omega)]
      rfl
    have P' : LayoutView o v base stride (2^H) (h+1) := fun r hr j hj =>
      layout_step hh P view r hr j hj
    have hb' : v.reg 40=word b base := (keep 40 (by decide)).trans B
    have hs' : v.reg 41=word b stride := (keep 41 (by decide)).trans S
    have hd' : v.reg 42=word b (2^H) := (keep 42 (by decide)).trans D
    obtain ⟨t,k',exec,cost,T,f⟩ := ih (h:=h+1) (by omega) hb' hs' hd' K' A' P'
    refine ⟨t,_,.more (K ▸ wNonzero ck (by omega)) (.seq run (block_exec _ _)) exec,
      ?_,T,fun z hz => (f z hz).trans (frame z hz)⟩
    rw [Nat.mul_succ]
    simp only [tileAdvance,List.length_cons,List.length_nil]
    omega

def tileBound (L H : ℕ) := 4+(11+29*L)*H

theorem tile_exec (R : TileRoom b base stride (2^H)) (A : TileArgs s base stride H) :
    ∃ t ticks, Exec tile s ticks t ∧ ticks≤tileBound (2^H) H ∧
      Transposed s t base stride (2^H) ∧ TileFrame s t base stride (2^H) := by
  let u := execute tileBegin s
  have sig : Signals u 0 := ⟨rfl,rfl,rfl⟩
  have P : LayoutView s u base stride (2^H) 0 := by intro r hr j hj; rw [splice_zero,splice_zero]; rfl
  obtain ⟨t,n,run,charge,correct,frame⟩ :=
    tileStages_exec (s:=u) R (show 0+H=H by omega) A.base A.stride A.size A.depth sig P
  exact ⟨t,3+n,.seq (block_exec _ _) run,by unfold tileBound;omega,correct,frame⟩

theorem compiled_tile (R : TileRoom b base stride (2^H))
    (A : TileArgs s base stride H) (pc : tile.span < 2^b) :
    ∃ t ticks, RAM.run (compile tile) (ticks+1) (word b 0) s = some t ∧
      ticks+1≤tileBound (2^H) H+1 ∧ Transposed s t base stride (2^H) ∧ TileFrame s t base stride (2^H) := by
  obtain ⟨t,k,run,charge,correct,frame⟩ := tile_exec R A
  exact ⟨t,k,run.run_compile pc,by omega,correct,frame⟩

theorem tile_saves (z : Reg) (h : z.val<43 ∨ 56<z.val) :
    Rows.saves z tile = true := by
  have neq (d : Reg) (lo : 43≤d.val) (hi : d.val≤56) : z≠d := by intro he; subst z; omega
  simp [tile,tileBegin,tileAdvance,tileStages,Rows.saves,Rows.silent,block,
    stage_saves z (by omega),neq 43 (by decide) (by decide),neq 44 (by decide) (by decide),
    neq 46 (by decide) (by decide),neq 56 (by decide) (by decide)]

end WMI.StepTranspose

import WMI.SearchTallPost

/-!
# Single tall command on the native live crossing ports

The command reads the same fresh source list at every invocation; no
advice about a later row list, rank update or terminal path is used.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}
variable {T : Config} {inner : Cmd} {α time : ℝ} {N space : ℕ}
variable {quota : ℝ}
open WMI.PivotCache.CrossBlock
variable {off before valid base upL raw vt h fee L : ℕ} {W : Numeric.Warp} {M : Meta}
variable {origin : State b}

variable {D : Cache K a ((p+1)*2^H)} {f : Fin a → ℕ → K}

structure Bounds (b q H bank d a k y p valid : ℕ) (M : Meta) (W : Numeric.Warp)
    (ids : ℕ → ℕ) : Prop where
  compute : Room (lift W M q H) b q H a k y bank ids
  add : Patch b q d a (p+1) M W
  base : Slice.GatherRoom b q W.zp M.line W.rs W.dst W.off (2^H) a (p+1) ids
  depth : W.vs=H
  len : y=p*2^H+valid
  tail : 0<valid
  short : valid≤2^H
  extra : W.dst+p*q+a*((p+1)*q)≤2^b
  last : Planes.endDst (W.radix+(W.radix-W.lease)) q H y a≤d
  temp : W.radix+y*Rows.stride a q (2^H)≤d

theorem Bounds.retain
    (B : Bounds b q H bank d a k y p valid M W ids)
    (fr : Region (lift W M q H) bank q H a k y s t) :
    Numeric.Local M d s t ∧ Numeric.Held W.dst s t := by
  have sep := B.add.scratch
  have floor := B.add.dst
  have hi := B.add.endSrc
  have mid := B.compute.slab
  have cold := B.compute.cold
  have last := B.last
  have work := B.temp
  have patch := B.add.sep
  have ord := B.compute.work
  unfold Region at fr
  simp only [lift] at fr mid cold ord
  have ds : W.dst≤W.scratch := (Nat.le_add_right _ _).trans sep
  have sl : W.scratch+q≤W.lease := (Nat.le_add_right _ _).trans ord
  have lr : W.lease≤W.radix := (Nat.le_add_right _ _).trans mid
  have rd : W.radix≤d := (Nat.le_add_right _ _).trans work
  have aux : W.dst≤W.scratch+q+2^H := ds.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have mid' : W.scratch+q+2^H+a*Rows.stride k q (2^H)≤d := cold.trans (lr.trans rd)
  clear patch sep cold
  constructor
  · intro z hz
    change z.val<M.spill+16 ∨ d≤z.val at hz
    exact fr z (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro z hz
    change z.val<W.dst at hz
    exact fr z (by omega) (by omega) (by omega) (by omega) (by omega)

omit [Field K] in
theorem shift_base
    (baseRoom : Slice.GatherRoom b q W.zp M.line W.rs W.dst W.off (2^H) a (p+1) ids)
    (F : Slice.PartialSource enc s W.zp W.rs W.off (2^H) a (p+1) y ids f)
    (fr : Numeric.Held W.dst s t) :
    Slice.PartialSource enc t W.zp W.rs W.off (2^H) a (p+1) y ids f := by
  intro i j lane hl off right
  have hi := baseRoom.sourceLow _ i.isLt
  have bound := baseRoom.bound
  have step := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at step
  exact PlaneTerm.enc_keep enc (by omega) (fun z _ _ => fr z (by omega)) (F _ _ _ hl off right)

theorem retained_index (I : IndexCopy.Index s table a ids) (lo : table+a≤x)
    (fit : x≤2^b) (fr : Numeric.Held x s t) : IndexCopy.Index t table a ids := by
  intro i hi
  exact (fr _ (by rw [word_exact (by omega)];omega)).trans (I i hi)

def command (enc : K ≃ Fin q) (inner : Cmd) :=
  Cmd.seq (block (store++shift q)) (.seq (pipeline enc inner) (post enc))
def overhead (q a k y H w : ℕ) := 28 + flowCost q a k y H + postCost q a w

theorem command_run
    (args : Numeric.Pins s M W a k (p+1) (2^H) y ids)
    (B : Bounds b q H bank d a k y p valid M W ids)
    (data : Values enc (lift W M q H) s H ids A Y B.compute.fwd.lanes)
    (kernel : Recipe inner enc (lift W M q H) b bank a k y H quota)
    (table : IndexCopy.Index s W.table (max a (p+1)) id)
    (F : Slice.PartialSource enc s W.zp W.rs W.off (2^H) a (p+1) y ids f)
    (correct : ∀ i (j : Fin ((p+1)*2^H)), Slice.zeroAfter W.off y f i (W.off+j.val)+
        expand (fun z u => (A*Y) z u) i j.val = D.eval i j) :
    ∃ t j, Exec (command enc inner) s j t ∧
      ((j+1:ℕ):ℝ) ≤ quota + (overhead q a k y H (p+1):ℝ) ∧
      StripeResult enc D t W.out ∧ t.reg 211=s.reg 211 ∧ Numeric.Local M d s t := by
  have lower : W.lease≤W.radix := (Nat.le_add_right _ _).trans B.compute.slab
  have fitPtr : W.radix<2^b := (Nat.le_add_right _ _).trans_lt (B.temp.trans_lt B.add.fit)
  obtain ⟨regs,stash,_,r⟩ := prepare (q:=q) args B.depth fitPtr lower
  let v := WMI.RAM.execute (store++shift q) s
  have warm : Exec (block (store++shift q)) s 28 v := block_exec _ _
  obtain ⟨u,j,run,price,frame,hold,_,_,corr⟩ := pipeline_run regs B.compute data kernel
  obtain ⟨old,fr⟩ := B.retain frame
  have fit : W.dst≤2^b := (Nat.le_add_right _ _).trans B.base.bound
  have small : y<2^b := (Nat.le_add_right _ _).trans_lt B.compute.rev.xyz
  obtain ⟨t,done,res,same,keep⟩ := post_run (stash.stable hold) B.add
    (retained_index (s:=v) table B.add.tbl fit fr)
    B.base (retained_index (s:=v) args.id B.base.indicesLow fit fr)
    (shift_base (s:=v) B.base F fr) small B.len B.tail B.short B.extra corr correct
  refine ⟨_,_,.seq warm (.seq run done),?_,res,same.trans ((hold _ (by decide)).trans r),
    fun z hz => (keep _ hz).trans (old _ hz)⟩
  unfold overhead
  push_cast at price ⊢; linarith only [price]

end WMI.Search.Gather.Tall

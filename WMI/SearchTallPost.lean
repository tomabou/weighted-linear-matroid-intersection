import WMI.SearchTallPatch

/-!
# Native base packet gather after the return-stride transpose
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
def post (enc : K ≃ Fin q) :=
  Cmd.seq (block (pullBase q)) (.seq (Slice.masked enc) (stitch enc))
def postCost (q a w : ℕ) := 11+(Slice.maskedCost q a w + addCost q a w)

theorem post_run
    (stash : Stash s W M a y (p+1) (2^H))
    (room : Patch b q d a (p+1) M W)
    (table : IndexCopy.Index s W.table (max a (p+1)) id)
    (baseRoom : Slice.GatherRoom b q W.zp M.line W.rs W.dst W.off (2^H) a (p+1) ids)
    (index : IndexCopy.Index s M.line a ids)
    (F : Slice.PartialSource enc s W.zp W.rs W.off (2^H) a (p+1) y ids f)
    (small : y<2^b) (len : y=p*2^H+valid) (tail : 0<valid) (short : valid≤2^H)
    (extra : W.dst+p*q+a*((p+1)*q)≤2^b)
    (corr : Full enc s (W.radix+(W.radix-W.lease)) H (fun j i => (A*Y) j i))
    (correct : ∀ i (j : Fin ((p+1)*2^H)), Slice.zeroAfter W.off y f i (W.off+j.val)+
        expand (fun z u => (A*Y) z u) i j.val = D.eval i j) :
    ∃ t, Exec (post enc) s (postCost q a (p+1)) t ∧
      StripeResult enc D t W.out ∧ t.reg 211=s.reg 211 ∧ Numeric.Local M d s t := by
  obtain ⟨args,amount,state,r⟩ := stash.load (q:=q) baseRoom.lanes baseRoom.off
  have part := parts len tail short
  let w := execute (pullBase q) s
  obtain ⟨u,run,fr,image,kept⟩ := Slice.masked_exec_saved (s:=w) (valid:=valid)
    args baseRoom index (f:=f) (by rw [←len];exact F)
    (by rw [←len];exact amount) (by rwa [←len]) short extra
  rw [←len] at image
  have sep := room.sep
  have floor := room.dst
  have high := room.endSrc
  have top := room.fit
  have tlo := room.tbl
  have temp := room.scratch
  have stash' := state.stable (t:=u) (fun z hz => kept _ (by unfold Slice.MaskKeep;omega))
  have table' : IndexCopy.Index u W.table (max a (p+1)) id := by
    intro j hj
    have eq : (word b (W.table+j)).val=W.table+j := word_exact (by omega)
    exact (fr _ (.inl (by omega))).trans (table _ hj)
  have corr' : Full enc u (W.radix+(W.radix-W.lease)) H (fun j i => (A*Y) j i) := by
    unfold Full at corr ⊢
    rw [part] at corr ⊢
    intro i j l hl
    have hi := Nat.mul_le_mul_right ((p+1)*q) (Nat.succ_le_of_lt i.isLt)
    have hj := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at hi hj
    exact PlaneTerm.enc_keep enc (by omega) (fun z _ _ => fr _ (.inr (by omega))) (corr _ _ l hl)
  obtain ⟨t,done,res,live,frame⟩ := stitch_run stash' room table' image corr' part correct
  refine ⟨_,.seq (block_exec _ _) (.seq run done),res,
    live.trans ((kept _ (by unfold Slice.MaskKeep; decide)).trans r),?_⟩
  intro z hz
  exact (frame z hz).trans (fr _ (by omega))

end WMI.Search.Gather.Tall

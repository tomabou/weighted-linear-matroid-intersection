import WMI.SearchTallPort

/-!
# Add the tall correction and deliver a native stripe result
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

structure Patch (b q d a w : ℕ) (M : Meta) (W : Numeric.Warp) : Prop where
  packet : IndexCopy.RectRoom b q W.dst W.table W.table q (w*q) W.out w a id id
  tbl : W.table+max a w≤W.dst
  dst : M.spill+16≤W.dst
  scratch : W.dst+a*(w*q)≤W.scratch
  sep : W.scratch+q≤W.radix+(W.radix-W.lease)
  endSrc : W.radix+(W.radix-W.lease)+a*(w*q)≤d
  output : M.spill+16≤W.out
  high : W.out+w*(a*q)≤d
  fit : d<2^b

def stitch (enc : K ≃ Fin q) := Cmd.seq (block (addSetup q)) (.seq (PlaneRect.rect enc) (stripeOutput q))
def addCost (q a w : ℕ) := 14+(PlaneRect.rectCost q a w+stripeCost q a w)

theorem stitch_run
    (stash : Stash s W M a y (p+1) (2^H))
    (room : Patch b q d a (p+1) M W)
    (table : IndexCopy.Index s W.table (max a (p+1)) id)
    (image : Slice.Output enc s W.dst W.off (2^H) a (p+1) f)
    (corr : Full enc s (W.radix+(W.radix-W.lease)) H (fun j i => (A*Y) j i))
    (part : Rows.parts y (2^H)=p+1)
    (correct : ∀ i (j : Fin ((p+1)*2^H)), f i (W.off+j.val)+
        expand (fun z u => (A*Y) z u) i j.val = D.eval i j) :
    ∃ t, Exec (stitch enc) s (addCost q a (p+1)) t ∧
      StripeResult enc D t W.out ∧ t.reg 211=s.reg 211 ∧ Numeric.Local M d s t := by
  obtain ⟨packet,tbl,dst,scratch,sep,endSrc,output,high,fit⟩ := room
  obtain ⟨R,S,r⟩ := stash.add (q:=q)
  have G : PlaneRect.Room b q W.dst (W.radix+(W.radix-W.lease)) W.scratch a (p+1) ((p+1)*q) ((p+1)*q) :=
    ⟨by omega,by omega,by omega,packet.widthFit,packet.heightFit,packet.qFit,
      le_rfl,le_rfl,.inl scratch,.inr sep,.inl (by omega)⟩
  obtain ⟨u,run,fr,sum⟩ := PlaneRect.rect_exec enc R G
  have saved (z : Reg) (hz : 160≤z.val ∧ z.val<236) :
      u.reg z=(execute (addSetup q) s).reg z :=
    Rows.saved run _ ((Bool.and_eq_true _ _).mp (PanelKernel.patch_high enc z hz.1
      (by rintro rfl;omega))).2
  have A' : StripeArgs u a (p+1) W.dst W.out W.table :=
    ⟨(saved _ (by decide)).trans S.source,(saved _ (by decide)).trans S.dest,
      (saved _ (by decide)).trans S.table,(saved _ (by decide)).trans S.rows,
      (saved _ (by decide)).trans S.columns⟩
  have I : IndexCopy.Index u W.table (max a (p+1)) id := by
    intro i hi
    have eq : (word b (W.table+i)).val=W.table+i := word_exact (by omega)
    exact (fr _ (fun j _ => .inl (by omega)) (.inl (by omega))).trans (table i hi)
  have h := aligned (s:=execute (addSetup q) s) image corr part correct sum
  obtain ⟨t,close,frame,result⟩ := CrossBlock.stripe_exec A' packet
    (identity_sub I (by omega)) (identity_sub I (by omega)) h
  refine ⟨_,.seq (block_exec _ _) (.seq run close),result,?_,?_⟩
  · have hs : Rows.saves 211 (stripeOutput q)=true :=
      (Bool.and_eq_true _ _).mpr ⟨by rfl,IndexCopy.rect_saves _ (by decide)⟩
    exact (Rows.saved close _ hs).trans ((saved _ (by decide)).trans r)
  · intro z hz
    refine (frame _ (by omega)).trans (fr _ ?_ (by omega))
    intro i hi
    have le := Nat.mul_le_mul_right ((p+1)*q) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at le
    omega

end WMI.Search.Gather.Tall

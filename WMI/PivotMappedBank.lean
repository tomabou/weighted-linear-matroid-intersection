import WMI.PivotMappedMove
import WMI.PivotMaybeFlush

/-! # A suspended, priority-ordered bank can pivot and flush without reshuffling -/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed WMI.Packed.Walk
variable {F : Type} [Field F] {b q r n L g N fwd inv mapBase : ℕ}
  {s t : State b} {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b}
  {C : Cache F r (r+n)} {i : Fin r} {j : Fin n}
  {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r}
  {P : Fin (r+n) ≃ Fin (r+n)}

def mappedPivot (e : F ≃ Fin q) (g : ℕ) : Cmd :=
  .seq (block (restore g)) (.seq (MappedMove.code e) (block (save g)))

def mappedTicks (q g r k total L logical phys : ℕ) :=
  (g+32)+(MappedMove.ticks q r k total L logical phys+(g+32))

theorem mappedPivot_exec (H : Suspended e (CrossBlock.permute P C) s hL hb g N) (head : Header s N)
    (hCap : C.history.length < Cost.blockSize r) (a : Labels.Args s fwd inv i j)
    (p : Labels.Image s fwd inv z.labels) (M : Position.Image s mapBase P)
    (mPtr : s.reg 99=word b mapBase) (lo : inv+(r+n)≤mapBase)
    (hi : mapBase+(r+n)≤ptr g N) (fwd1 : 1<fwd) (eval : C.eval=z.A) :
    ∃ t, Exec (mappedPivot e g) s
      (mappedTicks q g r C.history.length (r+n) L (z.free j).val (P.symm (z.free j)).val) t ∧
      Suspended e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) t hL hb g N ∧
      Labels.Image t fwd inv (z.swap i j).labels ∧ Position.Image t mapBase P ∧
      (C.push (C.prepare i (z.free j))).eval=(z.swap i j).A ∧
      (C.push (C.prepare i (z.free j))).history.length≤Cost.blockSize r ∧
      PackedPrep.External s t fwd inv (ptr g N) (top (raw g N) q r (r+n) L) r n ∧
      Header t N ∧ Controls s t := by
  obtain ⟨v,hR,hm,K,regR⟩ := resume H head
  have rc := controls_resume regR
  have ap := input_controls a rc
  have sep : inv+(r+n)≤ptr g N := lo.trans (by omega)
  have pp := PackedPrep.labels_keep p (raw:=raw g N)
    (sep.trans (Nat.le_add_right _ _)) (fun x _ => congrFun hm x)
  have mp := M.frame (t:=v) (fun x _ _ => congrFun hm x)
  have vPtr := (regR 99 (by decide) (by decide) (by decide) (by decide) (by decide)).trans mPtr
  have sep' : mapBase+(r+n)≤raw g N := hi.trans (Nat.le_add_right _ _)
  obtain ⟨w,hP,B,P',M',ev,k',fr,rg⟩ := MappedMove.exec K.ready hCap ap pp mp vPtr lo sep'
    K.columns K.lanes eval
  have hr₁ : (1:ℕ)<2^b := by have : b<2^b := Nat.lt_two_pow_self;omega
  have fwd_le : fwd≤ptr g N :=
    (Nat.le_add_right _ _).trans (p.bound.lo.trans ((Nat.le_add_right _ _).trans sep))
  have headW : Header w N := by
    unfold Header at *
    rw [fr _ (Or.inl (by rw [word_exact hr₁];exact fwd1))
      (Or.inl (by rw [word_exact hr₁];exact fwd1.trans_le (fwd_le.trans (Nat.le_add_right _ _)))),hm]
    exact head
  have w251 := (rg 251 (by unfold PackedPrep.Keep PackedPrep.geomReg;decide) (by decide)
    (by decide) (by decide) (by decide)).trans K.columns
  have w252 := (rg 252 (by unfold PackedPrep.Keep PackedPrep.geomReg;decide) (by decide)
    (by decide) (by decide) (by decide)).trans K.lanes
  have live : Live e (CrossBlock.permute P (C.push (C.prepare i (z.free j)))) w hL hb (raw g N) :=
    ⟨B,by
      rw [CrossBlock.permute_length]
      exact k'.trans (by unfold Cost.blockSize;have := Nat.sqrt_le_self r;omega),w251,w252⟩
  obtain ⟨t,hS,fs,ht⟩ := suspend live headW
  have p' := PackedPrep.labels_keep P' sep (fun x hx => fs x (Or.inl hx))
  have mm := M'.frame (t:=t) (fun x _ hx => fs x (Or.inl (hx.trans_le hi)))
  have headT : Header t N := by
    unfold Header at *
    rw [fs _ (Or.inl (by rw [word_exact hr₁];exact fwd1.trans_le fwd_le))]
    exact headW
  refine ⟨t,.seq hR (.seq hP hS),ht,p',mm,ev,k',?_,headT,
    fun w hw => ((controls_save hS) w hw).trans (((controls_pivot rg) w hw).trans (rc w hw))⟩
  intro x hmap hbank
  have hr : ptr g N≤raw g N := Nat.le_add_right _ _
  have ht : raw g N≤top (raw g N) q r (r+n) L := raw_le _ _ _ _ _
  have h₁ : x.val<raw g N ∨ top (raw g N) q r (r+n) L≤x.val :=
    hbank.imp (fun h => h.trans_le hr) id
  have h₂ : x.val<ptr g N ∨ ptr g N+13≤x.val :=
    hbank.imp id (fun h => ht.trans h)
  exact (fs x h₂).trans ((fr x hmap h₁).trans (congrFun hm x))

theorem afterLimit_permute :
    afterLimit (CrossBlock.permute P C)=CrossBlock.permute P (afterLimit C) := by
  unfold afterLimit
  rw [CrossBlock.permute_length]
  split
  · exact (CrossBlock.permute_flush P C).symm
  · rfl

end WMI.PivotCache.Bank


import WMI.PivotContext
import WMI.PivotBankSave
import WMI.PivotPackedCharge

/-! # Packed pivot as one call on a suspended dictionary
The other packed dictionary, both its backup registers and its data, can
be framed across the same call. No rescan or input copy occurs here.
-/
namespace WMI.PivotCache.Bank
open WMI.RAM WMI.Packed
variable {F : Type} [Field F] {b q r n L N g g' fwd inv : ℕ}
  {s t : State b} {e : F ≃ Fin q} {hL : 0<L} {hb : L≤b}
  {C D : Cache F r (r+n)} {i : Fin r} {j : Fin n}
  {z : WMI.GX.Layout (Fin (r+n)) (Fin n) F r}

def pivot (e : F ≃ Fin q) (g : ℕ) : Cmd :=
  .seq (block (restore g)) (.seq (PackedMove.code e) (block (save g)))

def pivotTicks (q g r k cols L enter : ℕ) :=
  (g+32)+(PackedMove.ticks q r k cols L enter+(g+32))

abbrev Control (w : Reg) : Prop :=
  w ∈ ([100,101,102,103,104,141,163,165,170,178,179] : List Reg)

def Controls (s t : State b) : Prop := ∀ w, Control w → t.reg w=s.reg w

theorem controls_resume
    (hm : ∀ w : Reg, w ∉ regs → w ≠ 89 → w ≠ 90 → w ≠ 185 → w ≠ 203 → t.reg w = s.reg w) :
    Controls s t := by
  intro w hw
  have ec : ∀ x, Control x → x ∉ regs ∧ x ≠ 89 ∧ x ≠ 90 ∧ x ≠ 185 ∧ x ≠ 203 := by
    intro x h
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide
  obtain ⟨a,b,c,d,e⟩ := ec w hw
  exact hm w a b c d e

theorem controls_save {steps : ℕ} (h : Exec (block (save g)) s steps t) : Controls s t := by
  intro w hw
  have ec : ∀ x, Control x → x ≠ 89 ∧ x ≠ 90 ∧ x ≠ 185 ∧ x ≠ 203 := by
    intro x h
    simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide
  obtain ⟨a,b,c,d⟩ := ec w hw
  exact Rows.saved h _ (save_saves g w a b c d)

theorem controls_pivot (h : PackedMove.Saved s t) : Controls s t := by
  intro w hw
  simp only [Control,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst w <;>
    exact h _ (by unfold PackedPrep.Keep PackedPrep.geomReg; decide) (by decide)
      (by decide) (by decide) (by decide)

theorem input_controls (a : Labels.Args s fwd inv i j) (h : Controls s t) :
    Labels.Args t fwd inv i j := by
  constructor
  all_goals
    rw [h _ (by decide)]
    first | exact a.labels | exact a.inverse | exact a.rows | exact a.leaving | exact a.entering

theorem pivot_exec (H : Suspended e C s hL hb g N) (head : Header s N)
    (hCap : C.history.length < Cost.blockSize r) (a : Labels.Args s fwd inv i j)
    (p : Labels.Image s fwd inv z.labels) (sep : inv+(r+n)≤ptr g N) (fwd1 : 1<fwd)
    (eval : C.eval=z.A) :
    ∃ t, Exec (pivot e g) s (pivotTicks q g r C.history.length (r+n) L (z.free j).val) t ∧
      Suspended e (C.push (C.prepare i (z.free j))) t hL hb g N ∧
      Labels.Image t fwd inv (z.swap i j).labels ∧
      (C.push (C.prepare i (z.free j))).eval=(z.swap i j).A ∧
      (C.push (C.prepare i (z.free j))).history.length≤Cost.blockSize r ∧
      PackedPrep.External s t fwd inv (ptr g N) (top (raw g N) q r (r+n) L) r n ∧
      Header t N ∧ Controls s t := by
  obtain ⟨v,hR,hm,M,regR⟩ := resume H head
  have rc := controls_resume regR
  have ap := input_controls a rc
  have pp := PackedPrep.labels_keep p (raw:=raw g N)
    (sep.trans (Nat.le_add_right _ _)) (fun x _ => congrFun hm x)
  have sep' : inv+(r+n)≤raw g N := sep.trans (Nat.le_add_right _ _)
  obtain ⟨w,hP,P,P',ev,k',fr,rg⟩ := PackedMove.exec M.ready hCap ap pp sep'
    M.columns M.lanes eval
  have hr₁ : (1:ℕ)<2^b := by have : b<2^b := Nat.lt_two_pow_self; omega
  have fwd_le : fwd≤ptr g N := (Nat.le_add_right _ _).trans (p.bound.lo.trans ((Nat.le_add_right _ _).trans sep))
  have headW : Header w N := by
    unfold Header at *
    rw [fr _ (Or.inl (by rw [word_exact hr₁]; exact fwd1))
      (Or.inl (by rw [word_exact hr₁]; exact fwd1.trans_le (fwd_le.trans (Nat.le_add_right _ _)))),hm]
    exact head
  have ww := controls_pivot rg
  have w251 := (rg 251 (by unfold PackedPrep.Keep PackedPrep.geomReg; decide) (by decide)
    (by decide) (by decide) (by decide)).trans M.columns
  have w252 := (rg 252 (by unfold PackedPrep.Keep PackedPrep.geomReg; decide) (by decide)
    (by decide) (by decide) (by decide)).trans M.lanes
  have live : Live e (C.push (C.prepare i (z.free j))) w hL hb (raw g N) :=
    ⟨P,k'.trans (by unfold Cost.blockSize; have := Nat.sqrt_le_self r; omega),w251,w252⟩
  obtain ⟨t,hS,fs,ht⟩ := suspend live headW
  have p' := PackedPrep.labels_keep P' sep (fun x hx => fs x (Or.inl hx))
  have headT : Header t N := by
    unfold Header at *
    rw [fs _ (Or.inl (by rw [word_exact hr₁]; exact fwd1.trans_le fwd_le))]
    exact headW
  refine ⟨t,.seq hR (.seq hP hS),ht,p',ev,k',?_,headT,
    fun w hw => ((controls_save hS) w hw).trans ((ww w hw).trans (rc w hw))⟩
  intro x hmap hbank
  have hr : ptr g N≤raw g N := Nat.le_add_right _ _
  have ht : raw g N≤top (raw g N) q r (r+n) L := raw_le _ _ _ _ _
  have h₁ : x.val<raw g N ∨ top (raw g N) q r (r+n) L≤x.val :=
    hbank.imp (fun h => h.trans_le hr) id
  have h₂ : x.val<ptr g N ∨ ptr g N+13≤x.val :=
    hbank.imp id (fun h => ht.trans h)
  exact (fs x h₂).trans ((fr x hmap h₁).trans (congrFun hm x))

/-- Preservation of the inactive side, independent of whether that side
is before or after the selected arena. -/
theorem preserve_other (H : Suspended e D s hL hb g' N)
    (sep : inv+(r+n)≤ptr g' N)
    (gap : top (raw g' N) q r (r+n) L≤ptr g N ∨
      top (raw g N) q r (r+n) L≤ptr g' N)
    (fr : PackedPrep.External s t fwd inv (ptr g N) (top (raw g N) q r (r+n) L) r n) :
    Suspended e D t hL hb g' N := by
  apply H.frame
  intro x lo hi
  exact fr x (Or.inr (sep.trans lo)) (gap.imp (fun h => hi.trans_le h) (fun h => h.trans lo))

end WMI.PivotCache.Bank


import WMI.PivotRebaseMatch

/-!
# Two-bank digit-boundary rebase

Each numerical bank is restored, patched, and suspended before touching
the other one. Then the same two forward/inverse arrays used at cold
start are re-initialized. All scalar matching and price storage, plus the
outer loop counter spill, is preserved pointwise by these commands.
-/
namespace WMI.PivotCache.Rebase
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.GX WMI.GX.Net.Priority

variable {F : Type} [Field F] {b q r n g h d i : ℕ} {s t : State b}
  {e : F ≃ Fin q} {hb : logUnit n ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d (i+1)}

def pair (e : F ≃ Fin q) (g h : ℕ) :=
  Cmd.seq (bank e g) (.seq (bank e h) SlotsInit.both)

def cost (q g h : ℕ) := 376+28*q+2*g+2*h

theorem pair_exec (H : Present e B s hb g h)
    (hq : q≤b) (hb' : 1<b) (fit : P.cell n < 2^b)
    (m : Match a d i) (old : ∀ x, Seeded (B.cache x) (data m x)) :
    ∃ t k, Exec (pair e g h) s k t ∧ k ≤ cost q g h*(r*n) ∧
      Present e (book m) t hb g h ∧ Saved P s t r n := by
  have hr := H.space.pos
  have hn := H.space.rank
  have h₀ : SlotsInit.stop r n ≤ ptr g n := H.space.low false
  have h₁ : SlotsInit.stop r n ≤ ptr h n := H.space.low true
  have h₂ := P.arrays H.space
  have h₃ : endOf q r n g ≤ P.stop r n := P.priority H.space false
  have h₄ : endOf q r n h ≤ P.stop r n := P.priority H.space true
  have h₅ := H.space.gap
  have h₆ : ptr g n ≤ endOf q r n g :=
    (Nat.le_add_right _ 13).trans (Bank.raw_le _ _ _ _ _)
  have hs : SlotsInit.stop r n < 2^b := h₂.trans_lt ((P.region 0 H.space).1.trans_lt fit)
  have le : limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have hf : cols r n < 2^b := by unfold SlotsInit.stop at hs;omega
  have low (z : Word b) (hz : z.val < limit r n) : z.val < ptr g n ∧ z.val < ptr h n :=
    ⟨hz.trans_le (le.trans h₀),hz.trans_le (le.trans h₁)⟩
  have head := H.space.header
  have z₁ : (word b 1).val < limit r n := by rw [word_exact (by omega)];omega
  have z₀ : (word b 0).val < limit r n := by rw [word_exact (by omega)];omega
  obtain ⟨v,hv,V,fv⟩ := rebased (H.live false) H.cols hq hb' hf (fresh m false) (old false)
  have hvn : Header v n := (fv _ (Or.inl (low _ z₁).1)).trans H.cols
  have Hv := (H.live true).frame (t:=v) (fun z lo _ => fv _ (Or.inr (h₅.trans lo)))
  obtain ⟨w,hw,W,fw⟩ := rebased Hv hvn hq hb' hf (fresh m true) (old true)
  have hw₀ : w.mem (word b 0) = word b r :=
    (fw _ (Or.inl (low _ z₀).2)).trans ((fv _ (Or.inl (low _ z₀).1)).trans H.rows)
  have hw₁ : w.mem (word b 1) = word b n := (fw _ (Or.inl (low _ z₁).2)).trans hvn
  obtain ⟨t,k,ht,hk,ft,labels⟩ := Tags.maps ⟨hw₀,hw₁⟩ hr hn hs
  refine ⟨t,_,.seq hv (.seq hw ht),?_,⟨H.space,(ft _ (Or.inl z₀)).trans hw₀,
    (ft _ (Or.inl z₁)).trans hw₁,?_,labels,stable m,fun _ => Nat.zero_le _⟩,?_⟩
  · have hu := bound q g hr hn (logUnit n)
    have hd := bound q h hr hn (logUnit n)
    change bankTicks q r n (logUnit n) g+(bankTicks q r n (logUnit n) h+k) ≤ _
    unfold cost
    linarith only [hu,hd,hk]
  · intro x
    cases x
    · refine V.frame ?_
      intro z lo hi
      exact (ft _ (Or.inr (h₀.trans lo))).trans (fw _ (Or.inl (hi.trans_le h₅)))
    · exact W.frame (fun z lo _ => ft _ (Or.inr (h₁.trans lo)))
  · intro z hz
    rw [ft _ (by omega)]
    rw [fw _ (show z.val < ptr h n ∨ endOf q r n h ≤ z.val from by omega)]
    exact fv _ (show z.val < ptr g n ∨ endOf q r n g ≤ z.val from by omega)

theorem transition {out : Solver.Phase m} (full : out.state.deficit=0)
    (H : Present e B s hb g h)
    (A : Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B out)
    (clean : B.Empty) (hq : q≤b) (hb' : 1<b) (fit : P.cell n < 2^b) :
    ∃ t k, Exec (pair e g h) s k t ∧ k ≤ cost q g h*(r*n) ∧
      Present e (book (Solver.close m out full)) t hb g h ∧ Saved P s t r n :=
  pair_exec H hq hb' fit _ (carried H A clean full)

end WMI.PivotCache.Rebase

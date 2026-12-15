import WMI.PivotAxisCold
import WMI.PivotRebasePair

/-! # Next-scale transition for a canonical dyadic bank. -/
namespace WMI.PivotCache.Rebase.Register.Packet
open WMI.RAM WMI.Contract WMI.Packed WMI.Cost WMI.Cost.Trace
open WMI.PivotCache.Seed WMI.PivotCache.Bank WMI.PivotCache.Twin
open WMI.GX WMI.GX.Net.Priority
variable {F : Type} [Field F] {b q r n g h d i k y H Q : ℕ} {s t v : State b}
  {e : F ≃ Fin q} {hb : 2^H ≤ b} {η : ℝ} {P : Engines e η g h}
  {a : Problem F r n} {B : Book F r n} {m : Match a d (i+1)}


open WMI.PivotCache.TwinDual (bankTop bankEnd)
set_option maxHeartbeats 1000000

theorem carried {out : Solver.Phase m} {B : Book F r n}
    (D : Base P B s hb)
    (A : Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B out)
    (clean : B.Empty) (full : out.state.deficit=0) (x : Bool) :
    Seeded (B.cache x) (data (Solver.close m out full) x) := by
  have he : (B.cache x).history=[] := List.length_eq_zero_iff.mp (clean x)
  refine ⟨he,?_⟩
  intro row j hj
  have ht : (B.cache x).base = (B.layout x).A := by
    rw [← D.current]
    ext i k
    simp [Cache.eval,he]
  have eq := (Seed.index r n).apply_symm_apply j
  generalize (Seed.index r n).symm j=z at eq
  cases z with
  | inr i =>
    have hz : n+r+i.val=j.val := congrArg Fin.val eq
    omega
  | inl a =>
    rw [ht,←eq]
    unfold data
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply]
    have ha := finish (m:=m) (out:=out) full
    cases x
    · rw [A.left.field,out.q.grid.mat₀,ha.1]
      rfl
    · rw [A.right.field,out.q.grid.mat₁,ha.2]
      rfl

theorem pair_exec (D : Base P B s hb)
    (hL : 2^H≤n+2) (hq : q≤b) (hb' : 1<b) (fit : P.cell n < 2^b)
    (m : Match a d i) (old : ∀ x, Seeded (B.cache x) (data m x)) :
    ∃ t k, Exec (pair e g h) s k t ∧ k ≤ Rebase.cost q g h*(r*n) ∧
      Base P (book m) t hb ∧
      ∀ z : Word b, z.val < limit r n ∨ P.cell n-2 ≤ z.val → t.mem z=s.mem z := by
  have hr := D.addr.old.pos
  have hn := D.addr.old.rank
  have h₀ : SlotsInit.stop r n ≤ ptr g n := D.addr.old.low false
  have h₁ : SlotsInit.stop r n ≤ ptr h n := D.addr.old.low true
  have h₂ := P.arrays D.addr.old
  have h₃ : top (raw g n) q r (cols r n) (2^H)+4 ≤ P.cell n := beam D.addr hL false
  have h₄ : top (raw h n) q r (cols r n) (2^H)+4 ≤ P.cell n := beam D.addr hL true
  have h₅ := gap D.addr
  have h₆ : ptr g n ≤ top (raw g n) q r (cols r n) (2^H) :=
    (Nat.le_add_right _ 13).trans (Bank.raw_le _ _ _ _ _)
  have hs : SlotsInit.stop r n < 2^b := h₂.trans_lt ((P.region 0 D.addr.old).1.trans_lt fit)
  have le : limit r n ≤ SlotsInit.stop r n := Nat.le_add_right _ _
  have hf : cols r n < 2^b := by unfold SlotsInit.stop at hs;omega
  have low (z : Word b) (hz : z.val < limit r n) : z.val < ptr g n ∧ z.val < ptr h n :=
    ⟨hz.trans_le (le.trans h₀),hz.trans_le (le.trans h₁)⟩
  have head := D.addr.old.header
  have z₁ : (word b 1).val < limit r n := by rw [word_exact (by omega)];omega
  have z₀ : (word b 0).val < limit r n := by rw [word_exact (by omega)];omega
  obtain ⟨v,hv,V,fv⟩ := rebased (D.live false) D.cols hq hb' hf (Rebase.fresh m false) (old false)
  have hvn : Header v n := (fv _ (Or.inl (low _ z₁).1)).trans D.cols
  have Hv := (D.live true).frame (t:=v) (fun z lo _ => fv _ (Or.inr (h₅.trans lo)))
  obtain ⟨w,hw,W,fw⟩ := rebased Hv hvn hq hb' hf (Rebase.fresh m true) (old true)
  have hw₀ : w.mem (word b 0) = word b r :=
    (fw _ (Or.inl (low _ z₀).2)).trans ((fv _ (Or.inl (low _ z₀).1)).trans D.rows)
  have hw₁ : w.mem (word b 1) = word b n := (fw _ (Or.inl (low _ z₁).2)).trans hvn
  obtain ⟨t,k,ht,hk,ft,labels⟩ := Tags.maps ⟨hw₀,hw₁⟩ hr hn hs
  refine ⟨t,_,.seq hv (.seq hw ht),?_,⟨D.addr,(ft _ (Or.inl z₀)).trans hw₀,
    (ft _ (Or.inl z₁)).trans hw₁,?_,labels,stable m⟩,?_⟩
  · have hu := bound q g hr hn (2^H)
    have hd := bound q h hr hn (2^H)
    change bankTicks q r n (2^H) g+(bankTicks q r n (2^H) h+k) ≤ _
    unfold Rebase.cost
    linarith only [hu,hd,hk]
  · intro x
    cases x
    · refine V.frame ?_
      intro z lo hi
      exact (ft _ (Or.inr (h₀.trans lo))).trans (fw _ (Or.inl (hi.trans_le h₅)))
    · exact W.frame (fun z lo _ => ft _ (Or.inr (h₁.trans lo)))
  · intro z hz
    rw [ft _ (by omega)]
    rw [fw _ (show z.val < ptr h n ∨ top (raw h n) q r (cols r n) (2^H) ≤ z.val from by omega)]
    exact fv _ (show z.val < ptr g n ∨ top (raw g n) q r (cols r n) (2^H) ≤ z.val from by omega)

theorem transition {out : Solver.Phase m} (full : out.state.deficit=0)
    (D : Base P B s hb)
    (A : Aligned (Seed.index r n) finSumFinEquiv finSumFinEquiv B out)
    (clean : B.Empty) (hL : 2^H≤n+2) (hq : q≤b) (hb' : 1<b) (fit : P.cell n < 2^b) :
    ∃ t k, Exec (pair e g h) s k t ∧ k ≤ Rebase.cost q g h*(r*n) ∧
      Base P (book (Solver.close m out full)) t hb ∧
      ∀ z : Word b, z.val < limit r n ∨ P.cell n-2 ≤ z.val → t.mem z=s.mem z :=
  pair_exec D hL hq hb' fit _ (carried D A clean full)

end WMI.PivotCache.Rebase.Register.Packet

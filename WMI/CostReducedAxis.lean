import WMI.CostReducedConfigured
import WMI.SearchPriceCompactPaid
import WMI.SearchPriceCanonicalTrial
import WMI.PivotAxisBridge

/-! The genuinely sub-polynomial aspect controller is instantiated from
measured native searches, not oracle timings or host-produced cut lists. -/
namespace WMI.Cost.WideOuter.Reduced.Lifecycle
open WMI.RAM WMI.Contract WMI.Cold WMI.Cost WMI.Cost.Trace WMI.PivotCache WMI.Packed
open WMI.Cost.Wide
open WMI.Cost.WideOuter.Reduced.PrimitiveFee
open WMI.PivotCache.Bank WMI.PivotCache.TwinDual WMI.PivotCache.Rebase WMI.PivotCache.Rebase.Register
open WMI.Search.Build WMI.Search.Build.TrialRate WMI.Search.Build.Rebase
noncomputable section
variable {F : Type} [Field F] {Q : ℕ} {η : ℝ}
local instance decEqAxis : DecidableEq F := Classical.decEq F
variable {e : F ≃ Fin Q} {g h : ℕ}

theorem work_mono {E : Type} [DecidableEq E] {r k b y : ℕ}
    {D₀ D₁ : Matrix (Fin r) E F} {c : WMI.GX.Scale D₀ D₁}
    {u : WMI.GX.Net.Priority.Stage c E E} {s : State b} {Z : Layout r k}
    {B : Twin.Engines e η g h} {pre left right : Cmd} {K M : ℝ}
    (le : K≤M) (W : Register.Generic.HighWork B Z u s pre left right y K) :
    Register.Generic.HighWork B Z u s pre left right y M := by
  intro t A
  obtain ⟨J,L,h⟩ := W t A
  refine ⟨J,L,?_⟩
  intro i I eq p
  exact (h i I eq p).trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))

def CompactMeasuredProvider (B : Twin.Engines e η g h) (d qB cw y j : ℕ)
    (pre left right : Cmd) (time preFactor : ℝ) : Prop :=
  ∀ {r n : ℕ} (a : Problem F r n) (_ha : a.admissible d), 2≤r → WideFull.Mode n r qB →
    let b := wordBits cw n
    ∀ (hb : 1<b) {keep : Finset (Fin n)} {lab : Fin keep.card ≃ Kept keep} {i : ℕ}
      {m : Current a keep d (i+1)} {u s book perm f},
      keep.card≤r^2 → Budget m → u.q.cut=0 → Leaf B m lab hb (B.tier y) j u s book perm f →
      Register.Generic.Echo.Guard B 0 (show 2^0≤b from Nat.le_of_lt hb) (seedEquiv lab) u perm book s →
      ∀ t, Register.Generic.QueueStart B (VBank.Z B r keep.card 0 perm) s t →
        ∃ (D : WMI.Search.Build.Rebase.Map b) (base queue : ℕ) (preCost : ℕ→ℕ),
          WMI.GX.Net.Priority.Stage.Launch u (s.reg 141).val t (SlotsInit.index false r keep.card)
            (keybase r keep.card) (ptr (B.tier y) keep.card)
            (D.dynamic u (s.reg 141).val (ptr (B.tier y) keep.card) base queue e left right preCost)
            (prepare pre) (WMI.Search.Gather.Numeric.command false e left) (WMI.Search.Gather.Tall.probe e right) ∧
          ∀ h, 0<h → h≤r →
            Nonempty (MobileLedger u D e left right (s.reg 141).val base h 0 time η) ∧
            (preCost h:ℝ)≤preFactor*(r:ℝ)^4*L n^3

theorem compact_deploy (B : Twin.Engines e η g h) {d qB cw y j : ℕ} {pre left right : Cmd}
    {time preFactor : ℝ} (hη : 0≤η) (hhalf : η≤1) (CW : 0<cw)
    (ht : 0≤time) (hp : 0≤preFactor)
    (G : CompactMeasuredProvider B d qB cw y j pre left right time preFactor) :
    CompactDeploy B d qB cw y j (prepare pre) (WMI.Search.Gather.Numeric.command false e left)
      (WMI.Search.Gather.Tall.probe e right) (compactFullCoefficient Q cw time preFactor+4) := by
  intro r n a ha rank wide hb keep lab i m u s book perm f hk budget cut U guard
  have words : logUnit n≤wordBits cw n := Nat.le_mul_of_pos_left _ CW
  have rate := compact_full_tower (q:=Q) (cw:=cw) (r:=r) (k:=keep.card) ht hp words
  have tower : 1≤selectTower r keep.card (wordBits cw n) 4 3 := by
    unfold selectTower
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast (show 1≤w r keep.card by unfold w;omega)))
      (one_le_pow₀ (by exact_mod_cast (show 1≤wordBits cw n+1 by omega)))
  have K₀ := compactFullConstant_nonneg (q:=Q) (cw:=cw) (r:=r) (N:=n) ht hp
  have board : Register.Generic.HighWork B (VBank.Z B r keep.card 0 perm) u s (prepare pre)
      (WMI.Search.Gather.Numeric.command false e left) (WMI.Search.Gather.Tall.probe e right) (B.tier y)
      (5*compactFullConstant Q cw r n time preFactor+4) := by
    apply Register.Generic.high_from_caps ha.1 K₀
    intro t A
    obtain ⟨D,base,queue,invoice,E,C⟩ := G a ha rank wide hb hk budget cut U guard t A
    refine ⟨_,E,?_⟩
    intro h h₀ H
    obtain ⟨⟨M⟩,mp⟩ := C h h₀ H
    exact M.compact_per_measured D e left right _ _ _ _ invoice hη hhalf ht hb le_rfl ha.2.1
      (compact_grid_length ha.1 hk U.stamp.length) hp mp
  refine work_mono ?_ board
  nlinarith only [rate,tower]

def CompactProviders (B : Twin.Engines e η g h) (d : ℕ) : Prop :=
  ∃ minQ, ∀ (qB : ℕ), minQ≤qB →
    ∃ (y j minSpare : ℕ) (pre left right : Cmd), 3≤y ∧
    ∀ (spare : ℕ) (text : Program), minSpare≤spare →
      ∃ time preFactor, 0≤time ∧ 0≤preFactor ∧
        CompactMeasuredProvider B d qB (compactWidth (Q:=Q) text d qB spare) y j pre left right time preFactor

theorem compact_axis (B : Twin.Engines e η g h) (d : ℕ) (hg : 9≤g)
    (hη : 0≤η) (hhalf : η≤1) (P : CompactProviders B d) :
    Axis.CompactFamily e d η := by
  obtain ⟨q₀,S⟩ := P
  refine ⟨8,max q₀ (compactBranch B),?_⟩
  intro qB qB₀
  obtain ⟨y,j,minSpare,pre,left,right,hy,H⟩ := S qB (le_trans (le_max_left _ _) qB₀)
  let prep := prepare pre
  let L := WMI.Search.Gather.Numeric.command false e left
  let R := WMI.Search.Gather.Tall.probe e right
  obtain ⟨confSpare,conf⟩ := compact_configured B d y j prep L R hg hy hη hhalf
  refine ⟨compactCode B y j prep L R,max confSpare minSpare,?_⟩
  intro spare text ample
  obtain ⟨time,preFactor,T,PF,J⟩ := H spare text (le_trans (le_max_right _ _) ample)
  let C := compactWidth (Q:=Q) text d qB spare
  have C₀ : 0<C := factor_pos _ _ _ _
  let coeff := compactFullCoefficient Q C time preFactor+4
  have hn : 0≤coeff := by
    unfold coeff compactFullCoefficient preflightFactor compactFactor chargedFactor coefficientRate compactCoefficient
    positivity
  obtain ⟨M,Mok⟩ := exists_nat_gt (selectC B (B.tier y) j coeff)
  refine ⟨4,compactClock B y j M C,?_⟩
  intro r n a ha rank wide
  exact conf qB spare text coeff M ((le_max_right _ _).trans qB₀) ((le_max_left _ _).trans ample)
    hn Mok.le (compact_deploy B hη hhalf C₀ T PF J) a ha rank wide

end
end WMI.Cost.WideOuter.Reduced.Lifecycle


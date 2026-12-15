import WMI.SearchPriceCompactRate
import WMI.CostReducedEchoCoarse

/-! Compact native search invoices, ready for `compact_family`. We use
the original word width to bound the exact retained search, and fold
the actual doubling retry sum into the fixed pure scalar tariff. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Search WMI.Search.Cut WMI.Search.Build.Rebase
open WMI.GX WMI.GX.Net WMI.GX.Net.Priority WMI.Contract WMI.Cost
open WMI.Packed WMI.PivotCache WMI.PivotCache.Bank WMI.PivotCache.Rebase.Register WMI.Cost.Trace
open WMI.PivotCache.Twin (Engines)
open WMI.PivotCache.TwinDual
open WMI.Cost.WideOuter.Reduced.Lifecycle WMI.Cost.WideOuter.Reduced.PrimitiveFee
noncomputable section
variable {F E : Type} [Field F] [DecidableEq F] [DecidableEq E] {b r k N q g j y cw nav : ℕ}
variable {e : F ≃ Fin q} {η time : ℝ} {P : Engines e η g j}
variable {Z : TwinDual.Layout r k} {s : State b}
variable {D₀ D₁ : Matrix (Fin r) E F} {c : GX.Scale D₀ D₁} {A : Stage c E E}
variable {preflight left right : Cmd}

def compactPaidCoefficient (q cw nav : ℕ) (time : ℝ) : ℝ :=
  5*(preflightFactor cw nav+2*compactFactor q cw time)

theorem compactPaidCoefficient_nonneg (ht : 0≤time) :
    0≤compactPaidCoefficient q cw nav time := by
  unfold compactPaidCoefficient preflightFactor compactFactor chargedFactor coefficientRate compactCoefficient
  positivity

theorem compact_selected_tower (ht : 0≤time) (words : logUnit N≤b) :
    5*compactTrialConstant q cw nav r N time≤
      compactPaidCoefficient q cw nav time*selectTower r k b 4 3 := by
  have A0 : 0≤compactPaidCoefficient q cw nav time := compactPaidCoefficient_nonneg ht
  have D : (r:ℝ)≤(w r k:ℝ) := by exact_mod_cast (show r≤w r k by unfold w;omega)
  have E : L N≤((b+1:ℕ):ℝ) := by unfold L;exact_mod_cast words.trans (Nat.le_add_right _ _)
  have ℓ := L_pos N
  unfold compactTrialConstant selectTower
  rw [show (5:ℝ)*((preflightFactor cw nav+2*compactFactor q cw time)*(r:ℝ)^4*L N^3)=
    compactPaidCoefficient q cw nav time*((r:ℝ)^4*L N^3) by unfold compactPaidCoefficient;ring]
  gcongr

/-- Fixed executable launch plus a native billing certificate for each
valid trial of the actual compact archived graph. -/
def CompactMobileCaps (P : Engines e η g j) (Z : TwinDual.Layout r k)
    (A : Stage c E E) (s : State b) (preflight left right : Cmd)
    (y qWidth preMultiplier : ℕ) (time : ℝ) :=
  ∀ t, ArchiveStart P Z s t →
    ∃ (D : Map b) (base queue : ℕ) (pre : ℕ→ℕ),
      Stage.Launch A (s.reg 141).val t (SlotsInit.index false r k)
        (WMI.PivotCache.Rebase.keybase r k) (ptr y k) (D.dynamic A (s.reg 141).val (ptr y k) base queue e left right pre)
        (prepare preflight) (Gather.Numeric.command false e left) (Gather.Tall.probe e right) ∧
      ∀ h, 0<h → h≤r →
        Nonempty (MobileLedger A D e left right (s.reg 141).val base h 0 time η) ∧
        (pre h:ℝ)≤preflightFactor qWidth preMultiplier*L N*(r:ℝ)^2

theorem CompactMobileCaps.perCap
    (M : CompactMobileCaps (N:=N) P Z A s preflight left right y cw nav time)
    (hη : 0≤η) (upperη : η≤1) (ht : 0≤time) (hb : 1<b) (bits : b≤wordBits cw N)
    (hr : r≤N) (size : A.q.labels.length≤2*r^2) :
    PerCap P Z A s (prepare preflight) (Gather.Numeric.command false e left) (Gather.Tall.probe e right)
      y (compactTrialConstant q cw nav r N time) := by
  intro t arch
  obtain ⟨D,base,queue,pre,go,meter⟩ := M t arch
  refine ⟨_,go,?_⟩
  intro h h0 hi
  obtain ⟨⟨X⟩,preB⟩ := meter h h0 hi
  exact X.compact_per D e left right (s.reg 141).val (ptr y k) base queue pre
    hη upperη ht hb bits hr size preB

theorem CompactMobileCaps.search
    (M : CompactMobileCaps (N:=N) P Z A s preflight left right y cw nav time)
    (hη : 0≤η) (upperη : η≤1) (ht : 0≤time) (hb : 1<b) (bits : b≤wordBits cw N)
    (hr : 0<r) (ambient : r≤N) (size : A.q.labels.length≤2*r^2) :
    Generic.SearchWork P Z A s (prepare preflight) (Gather.Numeric.command false e left) (Gather.Tall.probe e right)
      y (5*compactTrialConstant q cw nav r N time) :=
  Generic.work_from_caps hr (compactTrialConstant_nonneg ht) (M.perCap hη upperη ht hb bits ambient size)

omit [DecidableEq F] [DecidableEq E] in
theorem compact_grid_length (hr : 0<r) (hk : k≤r^2) (labels : A.q.labels.length=k+r) :
    A.q.labels.length≤2*r^2 := by
  have R : r≤r^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ hr
  omega

/-- Additional measured, nonnegative preflight multiplier for the
full compact path, including variable-width native stripe headers. -/
def compactFullConstant (q cw r N : ℕ) (time preFactor : ℝ) :=
  (preFactor+preflightFactor cw 0+2*compactFactor q cw time)*(r:ℝ)^4*L N^3

def compactFullCoefficient (q cw : ℕ) (time preFactor : ℝ) : ℝ :=
  5*(preFactor+preflightFactor cw 0+2*compactFactor q cw time)

theorem compactFullConstant_nonneg {preFactor : ℝ} (ht : 0≤time) (hpre : 0≤preFactor) :
    0≤compactFullConstant q cw r N time preFactor := by
  have ℓ := L_pos N
  unfold compactFullConstant preflightFactor compactFactor chargedFactor coefficientRate compactCoefficient
  positivity

theorem compact_full_tower {preFactor : ℝ} (ht : 0≤time) (hpre : 0≤preFactor)
    (words : logUnit N≤b) :
    5*compactFullConstant q cw r N time preFactor≤
      compactFullCoefficient q cw time preFactor*selectTower r k b 4 3 := by
  have A0 : 0≤compactFullCoefficient q cw time preFactor := by
    unfold compactFullCoefficient preflightFactor compactFactor chargedFactor coefficientRate compactCoefficient
    positivity
  have D : (r:ℝ)≤(w r k:ℝ) := by exact_mod_cast (show r≤w r k by unfold w;omega)
  have E : L N≤((b+1:ℕ):ℝ) := by unfold L;exact_mod_cast words.trans (Nat.le_add_right _ _)
  have ℓ := L_pos N
  unfold compactFullConstant selectTower
  rw [show (5:ℝ)*((preFactor+preflightFactor cw 0+2*compactFactor q cw time)*(r:ℝ)^4*L N^3)=
    compactFullCoefficient q cw time preFactor*((r:ℝ)^4*L N^3) by unfold compactFullCoefficient;ring]
  gcongr

variable {preFactor : ℝ} {h : ℕ}

theorem MobileLedger.compact_per_measured (D : Map b) (enc : F ≃ Fin q) (left right : Cmd)
    (lo p base queue : ℕ) (pre : ℕ→ℕ) (X : MobileLedger A D enc left right lo base h 0 time η)
    (hη : 0≤η) (upperη : η≤1) (ht : 0≤time) (hb : 1<b) (bits : b≤wordBits cw N)
    (hr : r≤N) (sizes : A.q.labels.length≤2*r^2) (hp : 0≤preFactor)
    (preBound : (pre h:ℝ)≤preFactor*(r:ℝ)^4*L N^3) :
    (Trials.per (D.dynamic A lo p base queue enc left right pre) h:ℝ)≤
      compactFullConstant q cw r N time preFactor*Real.sqrt h := by
  let zero : ℕ→ℕ := fun _ => 0
  have ℓ := L_pos N
  have P := X.compact_per (nav:=0) D enc left right lo p base queue zero hη upperη ht hb bits hr sizes
    (show (zero h:ℝ)≤preflightFactor cw 0*L N*(r:ℝ)^2 by
      unfold zero preflightFactor;push_cast;positivity)
  have C : Trials.per (D.dynamic A lo p base queue enc left right pre) h=
      pre h+Trials.per (D.dynamic A lo p base queue enc left right zero) h := by
    simp only [Trials.per,Map.dynamic,zero,Nat.zero_add]
    omega
  have F : (pre h:ℝ)≤preFactor*(r:ℝ)^4*L N^3*Real.sqrt h :=
    preBound.trans (le_mul_of_one_le_right (by positivity) (X.geometry false).sqrtOne)
  unfold compactFullConstant
  rw [C,Nat.cast_add]
  unfold compactTrialConstant at P
  linarith only [P,F]

def CompactMeasuredCaps (P : Engines e η g j) (Z : TwinDual.Layout r k)
    (A : Stage c E E) (s : State b) (preflight left right : Cmd)
    (y : ℕ) (time preFactor : ℝ) :=
  ∀ t, ArchiveStart P Z s t →
    ∃ (D : Map b) (base queue : ℕ) (pre : ℕ→ℕ),
      Stage.Launch A (s.reg 141).val t (SlotsInit.index false r k)
        (WMI.PivotCache.Rebase.keybase r k) (ptr y k) (D.dynamic A (s.reg 141).val (ptr y k) base queue e left right pre)
        (prepare preflight) (Gather.Numeric.command false e left) (Gather.Tall.probe e right) ∧
      ∀ h, 0<h → h≤r →
        Nonempty (MobileLedger A D e left right (s.reg 141).val base h 0 time η) ∧
        (pre h:ℝ)≤preFactor*(r:ℝ)^4*L N^3

theorem CompactMeasuredCaps.search
    (M : CompactMeasuredCaps (N:=N) P Z A s preflight left right y time preFactor)
    (hη : 0≤η) (upperη : η≤1) (ht : 0≤time) (hb : 1<b) (bits : b≤wordBits cw N)
    (hr : 0<r) (ambient : r≤N) (size : A.q.labels.length≤2*r^2) (hp : 0≤preFactor) :
    Generic.SearchWork P Z A s (prepare preflight) (Gather.Numeric.command false e left) (Gather.Tall.probe e right)
      y (5*compactFullConstant q cw r N time preFactor) := by
  apply Generic.work_from_caps hr (compactFullConstant_nonneg ht hp)
  intro t arch
  obtain ⟨D,base,queue,pre,go,meter⟩ := M t arch
  refine ⟨_,go,?_⟩
  intro h h0 hi
  obtain ⟨⟨X⟩,preB⟩ := meter h h0 hi
  exact X.compact_per_measured D e left right (s.reg 141).val (ptr y k) base queue pre
    hη upperη ht hb bits ambient size hp preB

end
end WMI.Search.Build.TrialRate

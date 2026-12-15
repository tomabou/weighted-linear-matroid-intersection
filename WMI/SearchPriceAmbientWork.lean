import WMI.SearchPriceAmbientActual
import WMI.SearchDynamicWork

/-! From the real mobile trial in the archive, to the exact per-cap
clock required by the physical digit adapter. The preflight is
explicitly charged; no choice of a favorable accepted cap is used. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.PivotCache.Rebase.Register
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.Packed WMI.Packed.Tile
open WMI.Search.Build.Rebase
noncomputable section
variable {r N b H h q cw Q : ℕ} {η time preFactor : ℝ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

def trialConstant (q cw Q r N : ℕ) (time preFactor η : ℝ) :=
  (preFactor+2*ordinaryFactor q cw Q time)*L r^3*light r N (density N r Q η)

theorem trialConstant_nonneg (ht : 0≤time) (hp : 0≤preFactor) :
    0≤trialConstant q cw Q r N time preFactor η := by
  have d : 0≤density N r Q η := density_nonneg
  have ℓ := L_pos r
  unfold trialConstant ordinaryFactor chargedFactor coefficientRate ordinaryCoefficient light
  positivity

/-- The bounds supplied by the real cutoff and packed candidate producers.
They refer to the exact stage, lease, true active roots, and exact command
prices that occur in the actual retry. -/
structure MobileLedger (A : Priority.Stage c F₀ F₁) (D : Map b)
    (enc : K ≃ Fin q) (left right : Cmd) (lo base h H : ℕ) (time η : ℝ) where
  pos : Bool → ℕ → ℕ
  forestBound : ℕ
  hist : Bool → ℕ
  mono : Monotone (D.mobile base h).cut
  monotone : ∀ i, Monotone (pos i)
  zero : (D.mobile base h).cut 0=0
  count : (A.q.active lo).length≤r
  height : (D.mobile base h).height=Cuts.height r
  track : Track A.q.graph (Nested.full A.q.graph) (supply A)
      ((D.mobile base h).cut (0+2^(D.mobile base h).height)) (D.mobile base h).height
      forestBound (Nested.roots (A.q.active lo))
  span : ∀ side, pos side ((D.mobile base h).cut (0+2^(D.mobile base h).height)) -
      pos side ((D.mobile base h).cut 0) ≤ if side then r else A.q.labels.length+2*r
  geometry : ∀ side, CrossingBill.Geometry r A.q.labels.length h (2^H) (hist side)
  tariff : ∀ d<(D.mobile base h).height,
    ∀ x∈callsAt (normal r A.q.labels.length h) ((D.mobile base h).tree (D.start base h))
      (Nested.full A.q.graph) (Nested.roots (A.q.active lo)) d,
      ∀ side, PanelTariff q b H (hist side) (CallSize (pos side) x) (Cross.filterShift b) (Lane.planes r) side
        (if side then x.panel.snd else x.panel.fst) time η

theorem MobileLedger.ordinary (D : Map b) (enc : K ≃ Fin q) (left right : Cmd) (lo p base queue : ℕ)
    (pre : ℕ→ℕ) (X : MobileLedger A D enc left right lo base h H time η)
    (hη : 0≤η) (ht : 0≤time) (hb : 1<b) (bits : b≤wordBits cw N) (hh : H=depth r N Q)
    (hr : r≤N) (mode : Full.Mode N r Q) (width : A.q.labels.length≤2*N)
    (hp : 0≤preFactor)
    (preBound : (pre h:ℝ)≤preFactor*L r^3*light r N (density N r Q η)) :
    (Trials.per (D.dynamic A lo p base queue enc left right pre) h:ℝ)≤
      trialConstant q cw Q r N time preFactor η*Real.sqrt h := by
  let F := light r N (density N r Q η)
  have floor : 1≤Real.sqrt h := (X.geometry false).sqrtOne
  have d : 0≤density N r Q η := density_nonneg
  have f : 0≤F := by unfold F light;positivity
  have ℓ := L_pos r
  have preB := preBound.trans (le_mul_of_one_le_right (by positivity :
    0≤preFactor*L r^3*F) floor)
  have z := X.geometry false
  have u := Trials.normal_right_le (n:=A.q.labels.length) z.rank z.cutoff
  have cast : (normal r A.q.labels.length h true:ℝ)≤A.q.labels.length := by exact_mod_cast u
  have V := actual_grid_ordinary (A:=A) (D.mobile base h) X.mono X.pos X.monotone (A.q.active lo)
    X.count (D.start base h) X.forestBound X.zero X.track X.span le_rfl X.height X.hist X.geometry
    hη ht hb bits hh hr mode width (Gather.Numeric.command false enc left) (Gather.Tall.probe enc right)
    Trials.shield X.tariff
  change ((pre h+(D.mobile base h).fee+
    charge (Dual.bus b (Gather.Numeric.command false enc left) (Gather.Tall.probe enc right) Trials.shield)
      ((D.mobile base h).tree (D.start base h)) A.q.graph (A.q.active lo) (normal r A.q.labels.length h)+
    5*normal r A.q.labels.length h true+22:ℕ):ℝ)≤_
  unfold trialConstant
  push_cast at V ⊢
  change (pre h:ℝ)≤preFactor*L r^3*F*Real.sqrt h at preB
  change _+5*(A.q.labels.length:ℝ)+22 ≤
    (2*ordinaryFactor q cw Q time*L r^3*F)*Real.sqrt h at V
  change _≤(preFactor+2*ordinaryFactor q cw Q time)*L r^3*F*Real.sqrt h
  linarith only [preB,V,cast]

theorem MobileLedger.compact (D : Map b) (enc : K ≃ Fin q) (left right : Cmd) (lo p base queue : ℕ)
    (pre : ℕ→ℕ) (X : MobileLedger A D enc left right lo base h 0 time η)
    (hη : 0≤η) (ht : 0≤time) (hb : 1<b) (bits : b≤wordBits cw N) (hr : r≤N) :
    (Trials.per (D.dynamic A lo p base queue enc left right pre) h:ℝ)≤
      (pre h:ℝ)+compactFactor q cw time*L N^3*
        ((A.q.labels.length:ℝ)*Real.sqrt r*(r:ℝ)^η)*Real.sqrt h := by
  have z := X.geometry false
  have u := Trials.normal_right_le (n:=A.q.labels.length) z.rank z.cutoff
  have cast : (normal r A.q.labels.length h true:ℝ)≤A.q.labels.length := by exact_mod_cast u
  have V := actual_grid_compact (A:=A) (D.mobile base h) X.mono X.pos X.monotone (A.q.active lo)
    X.count (D.start base h) X.forestBound X.zero X.track X.span le_rfl X.height X.hist X.geometry
    hη ht hb bits hr (Gather.Numeric.command false enc left) (Gather.Tall.probe enc right)
    Trials.shield X.tariff
  change ((pre h+(D.mobile base h).fee+
    charge (Dual.bus b (Gather.Numeric.command false enc left) (Gather.Tall.probe enc right) Trials.shield)
      ((D.mobile base h).tree (D.start base h)) A.q.graph (A.q.active lo) (normal r A.q.labels.length h)+
    5*normal r A.q.labels.length h true+22:ℕ):ℝ)≤_
  push_cast at V ⊢
  linarith only [V,cast]

end
end WMI.Search.Build.TrialRate

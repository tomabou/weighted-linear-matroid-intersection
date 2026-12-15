import WMI.SearchPriceAmbientRate
import WMI.SearchTrialLease
import WMI.PivotRegisterRates

/-! Per-cap rate wrappers for the actual dispatcher and the retained
compact scale.  Original length and grid length remain distinct. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.PivotCache.Rebase.Register
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.Packed WMI.Packed.Tile
noncomputable section
variable {r n N b H h q cw Q : ℕ} {η time : ℝ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

def density (N r Q : ℕ) (η : ℝ) : ℝ := (r:ℝ)^η/Full.lanes N r Q

theorem density_nonneg : 0≤density N r Q η := by
  unfold density Full.lanes
  split
  · positivity
  · have := L_pos N
    positivity

theorem cross_geometry (hh : H=depth r N Q) (hr : 0<r) (hN : r≤N) (hn : N≤n)
    (mode : Full.Mode N r Q) (hp : 0<h) (hc : h≤r) {k : ℕ} (hk : (k:ℝ)≤2*Real.sqrt r) :
    CrossingBill.Geometry r n h (2^H) k := by
  refine ⟨hr,hN.trans hn,hp,hc,by positivity,?_,hk,?_⟩
  · push_cast
    exact (dyadic_fits hh hr hN mode).2.1
  · rcases scalar_or_packed hh hr with x|y
    · exact Or.inl x
    · exact Or.inr (y.trans hn)

theorem per_from_grid {J : Trials.Job} {S : ℝ}
    (hr : 0<J.r) (hc : h≤J.r) (transfer : (J.clocks h:ℝ)+5*(J.n:ℝ)+22≤S) :
    (Trials.per J h:ℝ)≤S := by
  apply le_trans _ transfer
  have w := Nat.mul_le_mul_left J.n hc
  have x : J.n*h+J.r-1<(J.n+1)*J.r := by rw [Nat.add_mul,Nat.one_mul];omega
  have v : normal J.r J.n h true≤J.n := by
    change (J.n*h+J.r-1)/J.r≤J.n
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hr).mpr x)
  exact_mod_cast (show Trials.per J h≤J.clocks h+5*J.n+22 by unfold Trials.per;omega)

theorem ordinary_light (ht : 0≤time) (width : n≤2*N) :
    ordinaryFactor q cw Q time*L r^3*((n:ℝ)*Real.sqrt r*density N r Q η)*Real.sqrt h ≤
    (2*ordinaryFactor q cw Q time*L r^3*light r N (density N r Q η))*Real.sqrt h := by
  have z := L_pos r
  have d : 0≤density N r Q η := density_nonneg
  have S : 0≤Real.sqrt r*density N r Q η := by positivity
  have w : (n:ℝ)≤2*N := by exact_mod_cast width
  have T := mul_le_mul_of_nonneg_right w S
  have Y : (n:ℝ)*Real.sqrt r*density N r Q η≤2*light r N (density N r Q η) := by
    unfold light
    linarith only [T,show (0:ℝ)≤N by positivity]
  have C : 0≤ordinaryFactor q cw Q time*L r^3 := by
    unfold ordinaryFactor chargedFactor coefficientRate ordinaryCoefficient
    positivity
  have F := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Y C) (Real.sqrt_nonneg h)
  convert F using 1;ring

theorem actual_grid_ordinary (G : Grid b) (mono : Monotone G.cut)
    (pos : Bool → ℕ → ℕ) (pm : ∀ i, Monotone (pos i))
    (ss : List Seed) (limit : ss.length≤r) (p U : ℕ) (cut : G.cut 0=0)
    (pass : Track A.q.graph (Nested.full A.q.graph) (supply A)
      (G.cut (0+2^G.height)) G.height U (Nested.roots ss))
    (span : ∀ side, pos side (G.cut (0+2^G.height))-pos side (G.cut 0) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (height : G.height=Cuts.height r)
    (hist : Bool → ℕ) (X : ∀ side, CrossingBill.Geometry r n h (2^H) (hist side))
    (hη : 0≤η) (htime : 0≤time) (hb₀ : 1<b) (hb : b≤wordBits cw N)
    (hh : H=depth r N Q) (hr : r≤N) (mode : Full.Mode N r Q) (width : n≤2*N)
    (left right : Cmd) (shield : Reg → Prop)
    (tariff : ∀ d<G.height, ∀ x∈callsAt (normal r n h) (G.tree p) (Nested.full A.q.graph) (Nested.roots ss) d,
      ∀ side, PanelTariff q b H (hist side) (CallSize (pos side) x) (Cross.filterShift b) (Lane.planes r) side
        (if side then x.panel.snd else x.panel.fst) time η) :
    ((G.fee+charge (Dual.bus b left right shield) (G.tree p) A.q.graph ss (normal r n h):ℕ):ℝ)+5*(n:ℝ)+22≤
    (2*ordinaryFactor q cw Q time*L r^3*light r N (density N r Q η))*Real.sqrt h := by
  have B := actual_grid_tariff G mono pos pm ss limit p U cut pass span actual height hist X hη
    (Cross.filterShift b) (Lane.planes r) htime left right shield tariff
  have C := ordinary_at hb (Cross.filterScale hb₀) hh height (X false).rank hr
    ((X false).rank.trans_le (X false).length) mode hη htime (X false).cut B
  exact C.trans (ordinary_light htime width)

theorem compact_polynomial (hr : 0<r) (hn : n≤r^2) (hc : h≤r)
    (hη : η≤1) (ht : 0≤time) :
    compactFactor q cw time*L N^3*((n:ℝ)*Real.sqrt r*(r:ℝ)^η)*Real.sqrt h≤
    compactFactor q cw time*((r:ℝ)^4*L N^3) := by
  have r1 : (1:ℝ)≤r := by exact_mod_cast hr
  have N0 := L_pos N
  have v : (r:ℝ)^η≤r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le r1 hη
  have s := Real.sqrt_le_sqrt (by exact_mod_cast hc : (h:ℝ)≤r)
  have n2 : (n:ℝ)≤(r:ℝ)^2 := by exact_mod_cast hn
  have Z : 0≤compactFactor q cw time*L N^3 := by
    unfold compactFactor chargedFactor coefficientRate compactCoefficient
    positivity
  calc
    _ ≤ compactFactor q cw time*L N^3*(((r:ℝ)^2)*Real.sqrt r*r)*Real.sqrt r := by gcongr
    _ = compactFactor q cw time*((r:ℝ)^4*L N^3) := by
      calc
        _ = compactFactor q cw time*L N^3*((r:ℝ)^3*(Real.sqrt r)^2) := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg r)];ring

theorem compact_linear (q cw : ℕ) (time : ℝ) (ht : 0≤time) :
    ∃ D : ℝ, 0<D ∧ ∀ {r n N Q h : ℕ} {η : ℝ}, 0<r → r≤N →
      WideFull.Mode N r Q → n≤r^2 → h≤r → η≤1 →
      compactFactor q cw time*L N^3*((n:ℝ)*Real.sqrt r*(r:ℝ)^η)*Real.sqrt h≤D*N := by
  obtain ⟨D,hD, B⟩ := WideFull.cost_poly 3
  have F0 : 0<compactFactor q cw time := by
    unfold compactFactor chargedFactor coefficientRate compactCoefficient
    positivity
  refine ⟨compactFactor q cw time*D,by positivity,?_⟩
  intro r n N Q h η hr hrN mode hn hc hη
  refine (compact_polynomial hr hn hc hη ht).trans ?_
  have V := mul_le_mul_of_nonneg_left (B hr hrN mode (by omega : 4≤Q+4)) F0.le
  convert V using 1;ring

theorem actual_grid_compact (G : Grid b) (mono : Monotone G.cut)
    (pos : Bool → ℕ → ℕ) (pm : ∀ i, Monotone (pos i))
    (ss : List Seed) (limit : ss.length≤r) (p U : ℕ) (cut : G.cut 0=0)
    (pass : Track A.q.graph (Nested.full A.q.graph) (supply A)
      (G.cut (0+2^G.height)) G.height U (Nested.roots ss))
    (span : ∀ side, pos side (G.cut (0+2^G.height))-pos side (G.cut 0) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (height : G.height=Cuts.height r)
    (hist : Bool → ℕ) (X : ∀ side, CrossingBill.Geometry r n h 1 (hist side))
    (hη : 0≤η) (htime : 0≤time) (hb₀ : 1<b) (hb : b≤wordBits cw N) (hr : r≤N)
    (left right : Cmd) (shield : Reg → Prop)
    (tariff : ∀ d<G.height, ∀ x∈callsAt (normal r n h) (G.tree p) (Nested.full A.q.graph) (Nested.roots ss) d,
      ∀ side, PanelTariff q b 0 (hist side) (CallSize (pos side) x) (Cross.filterShift b) (Lane.planes r) side
        (if side then x.panel.snd else x.panel.fst) time η) :
    ((G.fee+charge (Dual.bus b left right shield) (G.tree p) A.q.graph ss (normal r n h):ℕ):ℝ)+5*(n:ℝ)+22≤
    compactFactor q cw time*L N^3*((n:ℝ)*Real.sqrt r*(r:ℝ)^η)*Real.sqrt h := by
  have B := actual_grid_tariff G mono pos pm ss limit p U cut pass span actual height hist
    (H:=0) X hη (Cross.filterShift b) (Lane.planes r) htime left right shield tariff
  exact compact hb (Cross.filterScale hb₀) height (X false).rank (X false).length hr hη htime (X false).cut B

end
end WMI.Search.Build.TrialRate

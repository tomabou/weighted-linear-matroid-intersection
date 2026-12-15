import WMI.SearchPriceOverheadResidual
import WMI.SearchPriceChargeJoin
import WMI.GXSerial

/-! The real dispatcher cost joins the source-window routing proof
and the two native orientation kernels. No separate tape count or
fixed numerical request curve is supplied by a caller. -/
namespace WMI.Search.Build
open WMI.Search WMI.Search.Cut WMI.Search.Dual WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.Packed WMI.Packed.Tile Finset WMI.RAM
noncomputable section
variable {r n b h H q : ℕ} {η : ℝ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

def residualLevel (q b shift prices H r : ℕ) (time η : ℝ) : ℝ :=
  2*CrossingBill.coefficient q b shift prices H+(32+time*(32+168*(r:ℝ)^η))

theorem coefficient_log (q b shift r H : ℕ) :
    CrossingBill.coefficient q b shift (Lane.planes r) H≤
      200*(CrossingBill.numericalConstant q:ℝ)*(H+1)+
      18000+2100*((r+2).log2:ℝ)+2660*((shift:ℝ)+1)*b/(2:ℝ)^H := by
  have P : (CrossingBill.filterConstant (Lane.planes r):ℝ)≤360+42*((r+2).log2:ℝ) := by
    have p := Lane.planes_le r
    have b : CrossingBill.filterConstant (Lane.planes r)≤360+42*(r+2).log2 := by
      unfold CrossingBill.filterConstant
      omega
    exact_mod_cast b
  have C : ((Cross.rate shift+15:ℕ):ℝ)≤35*((shift:ℝ)+1) := by
    unfold Cross.rate
    push_cast
    have p : (0:ℝ)≤shift := by positivity
    linarith only [p]
  have L := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C (by norm_num : (0:ℝ)≤76))
      (by positivity : (0:ℝ)≤b)) (by positivity : (0:ℝ)≤(2:ℝ)^H)
  have M : 50*(CrossingBill.filterConstant (Lane.planes r):ℝ)≤18000+2100*((r+2).log2:ℝ) := by
    linarith only [P]
  have E : 76*(35*((shift:ℝ)+1))*b/(2:ℝ)^H=2660*((shift:ℝ)+1)*b/(2:ℝ)^H := by ring
  rw [E] at L
  unfold CrossingBill.coefficient
  linarith only [M,L]

theorem actual_grid_residual (G : Grid b) (mono : Monotone G.cut)
    (pos : Bool → ℕ → ℕ) (pm : ∀ i, Monotone (pos i))
    (ss : List Seed) (p U : ℕ) (cut : G.cut 0=0)
    (pass : Track A.q.graph (Nested.full A.q.graph) (supply A)
      (G.cut (0+2^G.height)) G.height U (Nested.roots ss))
    (span : ∀ side, pos side (G.cut (0+2^G.height))-pos side (G.cut 0) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (height : G.height=Cuts.height r)
    (hist : Bool → ℕ) (X : ∀ side, CrossingBill.Geometry r n h (2^H) (hist side))
    (hη : 0≤η) (shift prices : ℕ) {time : ℝ} (htime : 0≤time)
    (left right : Cmd) (shield : Reg → Prop)
    (tariff : ∀ d<G.height, ∀ x∈callsAt (normal r n h) (G.tree p) (Nested.full A.q.graph) (Nested.roots ss) d,
      ∀ side, PanelTariff q b H (hist side) (CallSize (pos side) x) shift prices side
        (if side then x.panel.snd else x.panel.fst) time η) :
    ((G.fee+charge (Dual.bus b left right shield) (G.tree p) A.q.graph ss (normal r n h):ℕ):ℝ)≤
      (stageCheap G A.q.graph ss (normal r n h) p:ℝ)+
      (G.height:ℝ)*residualLevel q b shift prices H r time η*CrossingBill.norm r n h (2^H) := by
  let T := Dual.bus b left right shield
  let F := Nested.full A.q.graph
  let roots := Nested.roots ss
  let meter := residualBill q b shift prices H hist pos time η
  have charged (d : ℕ) (hd : d<G.height) (x : Call (Twin b))
      (hx : x∈callsAt (normal r n h) (G.tree p) F roots d) :
      T.fee x.panel x.stream≤100*x.stream.length+meter x :=
    (residual_cell x shift prices left right shield (tariff d hd x hx)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 66≤100)) _)
  have exactB := grid_meter T G (normal r n h) p A.q.graph ss meter charged
  have B : ((G.fee+charge T (G.tree p) A.q.graph ss (normal r n h):ℕ):ℝ)≤
      (stageCheap G A.q.graph ss (normal r n h) p:ℝ)+
      ∑ d ∈ range G.height, ((((callsAt (normal r n h) (G.tree p) F roots d).map meter).sum:ℕ):ℝ) := by
    exact_mod_cast exactB
  have C : F.cut=G.cut 0 := cut.symm
  have L (d : ℕ) (hd : d∈range G.height) :
      ((((callsAt (normal r n h) (G.tree p) F roots d).map meter).sum:ℕ):ℝ)≤
      residualLevel q b shift prices H r time η*CrossingBill.norm r n h (2^H) :=
    residual_layer G mono pos pm F roots G.height 0 p d U C pass span actual
      (by rw [←height];exact (mem_range.mp hd).le) hist X hη shift prices htime
  refine B.trans (add_le_add_right ?_ _)
  refine (sum_le_sum L).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul]
  ring

theorem actual_grid_tariff (G : Grid b) (mono : Monotone G.cut)
    (pos : Bool → ℕ → ℕ) (pm : ∀ i, Monotone (pos i))
    (ss : List Seed) (limit : ss.length≤r) (p U : ℕ) (cut : G.cut 0=0)
    (pass : Track A.q.graph (Nested.full A.q.graph) (supply A)
      (G.cut (0+2^G.height)) G.height U (Nested.roots ss))
    (span : ∀ side, pos side (G.cut (0+2^G.height))-pos side (G.cut 0) ≤ if side then r else n+2*r)
    (actual : A.q.labels.length≤n) (height : G.height=Cuts.height r)
    (hist : Bool → ℕ) (X : ∀ side, CrossingBill.Geometry r n h (2^H) (hist side))
    (hη : 0≤η) (shift prices : ℕ) {time : ℝ} (htime : 0≤time)
    (left right : Cmd) (shield : Reg → Prop)
    (tariff : ∀ d<G.height, ∀ x∈callsAt (normal r n h) (G.tree p) (Nested.full A.q.graph) (Nested.roots ss) d,
      ∀ side, PanelTariff q b H (hist side) (CallSize (pos side) x) shift prices side
        (if side then x.panel.snd else x.panel.fst) time η) :
    ((G.fee+charge (Dual.bus b left right shield) (G.tree p) A.q.graph ss (normal r n h):ℕ):ℝ)≤
      65536*((G.height:ℝ)+1)^2*n+
      (G.height:ℝ)*residualLevel q b shift prices H r time η*CrossingBill.norm r n h (2^H) := by
  have a := actual_grid_residual G mono pos pm ss p U cut pass span actual height hist X hη shift prices htime
    left right shield tariff
  have N := stage_cheap G mono (X false).rank (X false).length actual ss limit height cut p U (normal r n h) pass
  have B : (stageCheap G A.q.graph ss (normal r n h) p:ℝ)≤65536*((G.height:ℝ)+1)^2*n := by exact_mod_cast N
  exact a.trans (add_le_add_left B _)

end
end WMI.Search.Build

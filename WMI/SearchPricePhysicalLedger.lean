import WMI.SearchPriceMobilePlan
import WMI.SearchBandTwin
import WMI.SearchPricePreflightTotal

/-! Both the crossing prices and the native header sweep refer to
the very same physically ordered band descriptor in the mobile map. -/
namespace WMI.Search.Build.TrialRate
open WMI.RAM WMI.Contract WMI.Cost WMI.Search WMI.Search.Cut WMI.Search.Dual
open WMI.Search.Recursive WMI.Search.Nested.Dispatch
open WMI.GX WMI.GX.Net WMI.Packed WMI.Search.Build.Rebase
open WMI.PivotCache WMI.PivotCache.Rebase.Register
noncomputable section
variable {r n N b H h q Q g g' gBox U base pc slot k : ℕ} {η time : ℝ} {E K F₀ F₁ : Type}
variable [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
variable {s : State b} {enc : K ≃ Fin q} {P : Twin.Engines enc η g g'}
variable {π : (E ⊕ Fin r) ≃ Fin (Seed.cols r n)} {θ : Equiv.Perm (Fin r)}
variable {B : Twin.Book K r n} {Z : TwinDual.Layout r n} {left right : Cmd}
variable {hist : Bool → ℕ} {lo u bb : ℕ}

theorem MobileLedger.of_layout (X : BandTwin.Shape A n) (hb : 2^H≤b) (keys : ℕ→ℕ)
    (size : n≤A.q.labels.length) (geometry : ∀ i, CrossingBill.Geometry r A.q.labels.length h (2^H) (hist i))
    (live : let D := BandTwin.layout X enc hb gBox base keys hist time η
      ResidentPlan P A π θ B Z s (D.mobile base h) left right
        (normal r A.q.labels.length h) H u bb U (D.start base h) pc) :
    Nonempty (MobileLedger A (BandTwin.layout X enc hb gBox base keys hist time η)
      enc left right lo base h H time η) := by
  let D := BandTwin.layout X enc hb gBox base keys hist time η
  change ResidentPlan P A π θ B Z s (D.mobile base h) left right
    (normal r A.q.labels.length h) H u bb U (D.start base h) pc at live
  have bound (i : Bool) : BandTwin.width r n i≤(if i then r else A.q.labels.length+2*r) := by
    cases i
    · simp only [BandTwin.width,Bool.false_eq_true,ite_false,Seed.cols];omega
    · simp [BandTwin.width]
  have root : (Nested.full A.q.graph).cut=keys 0 := live.initial.symm
  apply MobileLedger.of_plan (w:=BandTwin.width r n) (pos:=X.pos) live rfl bound geometry
  intro d hd x hx i
  have fee := BandTwin.layout_tariff X enc hb gBox base keys hist time η h d
    (Nested.full A.q.graph) (Nested.roots (A.q.active lo)) (normal r A.q.labels.length h) i root x hx
  unfold CallSize at fee
  rw [BandTwin.used_span] at fee
  exact fee

theorem layout_first_span (X : BandTwin.Shape A n) (i : Bool) (lo hi : ℕ) :
    BandTwin.first X i lo-BandTwin.first X i hi ≤ (if i then r else n+2*r) := by
  rw [←BandTwin.used_span]
  refine (BandTwin.span_cap X i lo hi).trans ?_
  cases i
  · simp only [BandTwin.width,Bool.false_eq_true,ite_false,Seed.cols];omega
  · simp [BandTwin.width]

theorem layout_native_header (X : BandTwin.Shape A n) (hb : 2^H≤b) (keys : ℕ→ℕ)
    (hr : 0<r) (hn : r≤n) (ordered : Monotone keys) (T : ℕ) :
    let D := BandTwin.layout X enc hb gBox base keys hist time η
    let G := D.mobile base h
    (navClock r G (D.start base h) T (2^H) (BandTwin.first X):ℝ)≤headerFactor T*L r^2*n := by
  intro D G
  exact native_header_charge G (D.start base h) T (2^H) (BandTwin.first X) rfl hr hn (Nat.two_pow_pos H)
    ordered (BandTwin.first_anti X) (fun i => layout_first_span X i ..)

/-- Cost certification uses this pure layout theorem even for a retry
which stops before the corresponding cap. The physical launch is still
provided by the native builder and is separately checked. -/
theorem MobileLedger.of_layout_spec (X : BandTwin.Shape A n) (hb : 2^H≤b) (keys : ℕ→ℕ)
    (order : Monotone keys) (zero : keys 0=0) (high : 2*A.q.top+1<keys (2^Cuts.height r))
    (size : n≤A.q.labels.length)
    (geometry : ∀ i, CrossingBill.Geometry r A.q.labels.length h (2^H) (hist i)) :
    Nonempty (MobileLedger A (BandTwin.layout X enc hb gBox base keys hist time η)
      enc left right lo base h H time η) := by
  let D := BandTwin.layout X enc hb gBox base keys hist time η
  let G := D.mobile base h
  let U := (32*(A.q.labels.length+r)+1)*2^G.height
  have root := supply_valid (G:=G) (U:=U) A lo high zero le_rfl
  have track := track_root A.q.graph G.height root.roots root.high root.size
  have span (i : Bool) : BandTwin.used X i (G.cut (0+2^G.height))-BandTwin.used X i (G.cut 0)≤
      (if i then r else A.q.labels.length+2*r) := by
    rw [BandTwin.used_span]
    refine (layout_first_span X i ..).trans ?_
    cases i
    · simp only [Bool.false_eq_true,ite_false];omega
    · simp
  refine ⟨⟨BandTwin.used X,U,hist,order,BandTwin.used_mono X,zero,
    (A.q.active_bound lo).trans (Nat.sub_le _ _),rfl,?_,span,geometry,?_⟩⟩
  · simpa only [Nat.zero_add] using track
  · intro d hd x hx i
    exact BandTwin.layout_tariff X enc hb gBox base keys hist time η h d
      (Nested.full A.q.graph) (Nested.roots (A.q.active lo)) (normal r A.q.labels.length h)
      i zero.symm x hx

theorem MobileLedger.of_layout_ordinary (X : BandTwin.Shape A n) (hb : 2^H≤b) (keys : ℕ→ℕ)
    (order : Monotone keys) (zero : keys 0=0) (high : 2*A.q.top+1<keys (2^Cuts.height r))
    (size : n≤A.q.labels.length) (sizeN : N≤A.q.labels.length)
    (depth : H=WMI.PivotCache.Rebase.Register.depth r N Q) (hr : 0<r) (hn : r≤N) (mode : Full.Mode N r Q)
    (h0 : 0<h) (h1 : h≤r) (inner : ∀ i, hist i≤blockSize r) :
    Nonempty (MobileLedger A (BandTwin.layout X enc hb gBox base keys hist time η)
      enc left right lo base h H time η) :=
  of_layout_spec X hb keys order zero high size (geometry_history depth hr hn sizeN mode h0 h1 inner)

theorem MobileLedger.of_layout_compact (X : BandTwin.Shape A n) (hb : 2^0≤b) (keys : ℕ→ℕ)
    (order : Monotone keys) (zero : keys 0=0) (high : 2*A.q.top+1<keys (2^Cuts.height r))
    (size : n≤A.q.labels.length) (hr : 0<r) (hn : r≤A.q.labels.length)
    (h0 : 0<h) (h1 : h≤r) (inner : ∀ i, hist i≤blockSize r) :
    Nonempty (MobileLedger A (BandTwin.layout X enc hb gBox base keys hist time η)
      enc left right lo base h 0 time η) :=
  of_layout_spec X hb keys order zero high size (geometry_compact hr hn h0 h1 inner)

end
end WMI.Search.Build.TrialRate

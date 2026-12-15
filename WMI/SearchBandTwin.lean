import WMI.SearchDynamicGeometry
import WMI.SearchBandOrder
import WMI.SearchBandSlots
import WMI.SearchNavPanelFee
import WMI.SearchPriceOverhead

/-! Canonical twin descriptors at the actual physical cut navigation.
Only their logical construction refers to the cut arrays and active
orders. The program emits these fields at the corresponding physical
addresses. Prices are fixed functions of the eventual row count. -/
namespace WMI.Search.Build.BandTwin
open WMI.RAM WMI.GX WMI.GX.Net WMI.Search WMI.Search.Cut WMI.Search.Nested.Dispatch
open WMI.Search.Dual WMI.Search.Build.Rebase WMI.Search.Build.Rebase.DynamicLayout
open WMI.Search.Gather WMI.Packed WMI.Packed.Tile WMI.PivotCache.Seed WMI.GX.Net.Lane

noncomputable section
variable {b r n H q g : ℕ} {K E F₀ F₁ : Type} [Field K] [DecidableEq E] [DecidableEq K]
variable {D₀ D₁ : Matrix (Fin r) E K} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}

def width (r n : ℕ) (side : Bool) := if side then r else cols r n

structure Shape (A : Priority.Stage c F₀ F₁) (n : ℕ) where
  pos : Bool → Node → ℕ
  inc : ∀ i, Band.Ascending A i (width r n i) (pos i)

def first (X : Shape A n) (side : Bool) := Band.first A side (width r n side) (X.pos side)
def used (X : Shape A n) (side : Bool) := Band.extent A side (width r n side) (X.pos side)

theorem first_anti (X : Shape A n) (side : Bool) : Antitone (first X side) :=
  Band.first_anti _ _ _ _

theorem used_mono (X : Shape A n) (side : Bool) : Monotone (used X side) :=
  Band.extent_mono _ _ _ _

theorem used_span (X : Shape A n) (side : Bool) (lo hi : ℕ) :
    used X side hi-used X side lo=first X side lo-first X side hi :=
  Band.span_eq

theorem span_cap (X : Shape A n) (side : Bool) (lo hi : ℕ) :
    used X side hi-used X side lo≤width r n side := (Nat.sub_le _ _).trans (Nat.sub_le _ _)

def makePanel (enc : K ≃ Fin q) (X : Shape A n) (side : Bool)
    (L : 2^H≤b) (g line records lo hi hist : ℕ) (time η : ℝ) : Panel b :=
  let slots := Band.slots (X.inc side) lo hi L
  let y := first X side lo-first X side hi
  let N := cols r n+b
  let proto := PanelLease.panel enc slots line N g r records (fun _ _ => 0)
  { proto with loadCost := fun v a => 21*v+24+Gather.lateCost proto a+
      CrossingBill.numerical side q a hist y H +
      ⌈time*(1+(if side then work y hist (Rows.parts a (2^H)) η
        else work a hist (Rows.parts y (2^H)) η))⌉₊ }

theorem panel_tariff (enc : K ≃ Fin q) (X : Shape A n) (side : Bool)
    (L : 2^H≤b) (g line records lo hi hist : ℕ) (time η : ℝ) :
    PanelTariff q b H hist (first X side lo-first X side hi) (b-1).log2 (planes r) side
      (makePanel enc X side L g line records lo hi hist time η) time η := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro v a
  exact le_rfl

def shell (X : Shape A n) (enc : K ≃ Fin q) (L : 2^H≤b) (g base δ : ℕ)
    (keys : ℕ→ℕ) : Grid b :=
  let C := cols r n
  let N := C+b
  let blank := makePanel enc X false L g 0 0 0 0 0 0 0
  ⟨Cuts.height r,DynamicLayout.step r C b N g,DynamicLayout.offset N g,
    C,base+δ+30*C,base+δ+62*C,base+δ,keys,fun _ => ⟨0,0,blank,blank⟩⟩

theorem pick_steps {G X : Grid b} (E : G.step=X.step) (i h j p : ℕ) :
    Nav.pick G i h j p=Nav.pick X i h j p := by
  induction h generalizing j p with
  | zero => rfl
  | succ h ih =>
    simp only [Nav.pick]
    have de : delta G h=delta X h := by unfold delta;rw [E]
    rw [de,E]
    split
    · rfl
    · split <;> apply ih

theorem where_geometry {G X : Grid b} (height : G.height=X.height) (step : G.step=X.step) (d i : ℕ) :
    Nav.whereAt G d i=Nav.whereAt X d i := by
  unfold Nav.whereAt
  rw [height]
  exact pick_steps step _ _ _ _

theorem line_geometry {G X : Grid b} (height : G.height=X.height) (step : G.step=X.step) (d i : ℕ) :
    Nav.lineAt G d i=Nav.lineAt X d i := by
  unfold Nav.lineAt
  rw [where_geometry height step]
  split
  · rfl
  · simp [leftBase,delta,step]

def comStart (r C b base δ : ℕ) := base+δ+DynamicLayout.count r C b+DynamicLayout.dist r
def addr (r C b base δ i : ℕ) := base+δ+headerDelta r C+i*headerStride r C b
def recOffset (r C b : ℕ) := 2*(C+b)+C*(planes r+1)

def lowerAt (G : Grid b) (d i : ℕ) :=
  ((Nav.whereAt G d i).map Nav.Address.low).getD 0

def twin (X : Shape A n) (enc : K ≃ Fin q) (L : 2^H≤b)
    (g base : ℕ) (keys : ℕ→ℕ) (hist : Bool→ℕ) (time η : ℝ) (δ i : ℕ) : Dual.Twin b :=
  let C := cols r n
  let N := C+b
  let S := shell X enc L g base δ keys
  let d := comStart r C b base δ
  let j := lowerAt S d i
  let line := Nav.lineAt S d i
  let a := addr r C b base δ i
  let right := line+PanelLease.extent N g
  ⟨a,right,makePanel enc X false L g line (a+105) (keys j) (keys i) (hist false) time η,
    makePanel enc X true L g right (a+105+recOffset r C b) (keys j) (keys i) (hist true) time η⟩

def layout (X : Shape A n) (enc : K ≃ Fin q) (L : 2^H≤b)
    (g base : ℕ) (keys : ℕ→ℕ) (hist : Bool→ℕ) (time η : ℝ) : Map b :=
  physical r (cols r n) (cols r n+b) g base keys (twin X enc L g base keys hist time η)

theorem lowerAt_of (loc : PlaceAt G d (h+1) j p) :
    lowerAt G d (j+2^h)=j := by
  unfold lowerAt Nav.whereAt
  rw [Nav.midpoint_at loc]
  rfl

theorem layout_at (X : Shape A n) (enc : K ≃ Fin q) (L : 2^H≤b)
    (g base : ℕ) (keys : ℕ→ℕ) (hist : Bool→ℕ) (time η : ℝ)
    (u h j p : ℕ)
    (loc : let D := layout X enc L g base keys hist time η
      PlaceAt (D.mobile base u) (D.start base u) (h+1) j p) :
    let D := layout X enc L g base keys hist time η
    let G := D.mobile base u
    let i := j+2^h
    let a := addr r (cols r n) b base (D.stride*u) i
    let line := leftBase G p h
    let l := G.cut j
    let k := G.cut i
    let right := line+PanelLease.extent (cols r n+b) g
    G.twin i = ⟨a,right,makePanel enc X false L g line (a+105) l k (hist false) time η,
      makePanel enc X true L g right (a+105+recOffset r (cols r n) b) l k (hist true) time η⟩ := by
  intro D G i a line l k right
  let S := shell X enc L g base (D.stride*u) keys
  let d := D.start base u
  have J : lowerAt S d i=j := by
    unfold lowerAt
    rw [where_geometry (G:=S) (X:=G) rfl rfl,_root_.WMI.Search.Build.Nav.whereAt,Nav.midpoint_at loc]
    rfl
  have Y : Nav.lineAt S d i=line := by
    rw [line_geometry (G:=S) (X:=G) rfl rfl]
    exact Nav.lineAt_of loc
  change Dual.Twin.mk a (Nav.lineAt S d i+PanelLease.extent (cols r n+b) g)
      (makePanel enc X false L g (Nav.lineAt S d i) (a+105)
        (keys (lowerAt S d i)) k (hist false) time η)
      (makePanel enc X true L g (Nav.lineAt S d i+PanelLease.extent (cols r n+b) g)
        (a+105+recOffset r (cols r n) b) (keys (lowerAt S d i)) k (hist true) time η)=_
  simp only [J,Y]
  rfl


theorem callsAt_geometry {G : Grid b} {root h j p depth : ℕ} {f : Frozen}
    {xs : List Token} {caps : Budget} {x : Call (Twin b)}
    (loc : PlaceAt G root h j p) (cut : f.cut=G.cut j)
    (mem : x∈callsAt caps (plan G h j p) f xs depth) :
    ∃ H J P, PlaceAt G root (H+1) J P ∧ x.panel=G.twin (J+2^H) ∧
      x.low=G.cut J ∧ x.graph.cut=G.cut (J+2^H) := by
  induction h generalizing j p f xs depth with
  | zero => simp [plan,callsAt] at mem
  | succ h ih =>
    cases depth with
    | zero =>
      simp only [plan,callsAt,List.mem_singleton] at mem
      subst x
      exact ⟨_,_,_,loc,rfl,cut,rfl⟩
    | succ depth =>
      simp only [plan,callsAt,List.mem_append] at mem
      rcases mem with up|dn
      · exact ih loc.hi rfl up
      · exact ih loc.lo cut dn

theorem layout_tariff (X : Shape A n) (enc : K ≃ Fin q) (L : 2^H≤b)
    (g base : ℕ) (keys : ℕ→ℕ) (hist : Bool→ℕ) (time η : ℝ)
    (u depth : ℕ) (f : Frozen) (xs : List Token) (caps : Budget) (side : Bool)
    (cut : f.cut=keys 0) :
    let D := layout X enc L g base keys hist time η
    let G := D.mobile base u
    ∀ x∈callsAt caps (G.tree (D.start base u)) f xs depth,
      PanelTariff q b H (hist side) (CallSize (used X side) x) (b-1).log2 (planes r) side
        (if side then x.panel.snd else x.panel.fst) time η := by
  intro D G x mem
  have edge : f.cut=G.cut 0 := cut
  obtain ⟨h,j,p,loc,eq,lo,hi⟩ := callsAt_geometry (.root : PlaceAt G (D.start base u) G.height 0 (D.start base u)) edge mem
  have B := layout_at X enc L g base keys hist time η u h j p loc
  change G.twin (j+2^h)=_ at B
  rw [eq,B]
  unfold CallSize
  rw [lo,hi,used_span]
  cases side <;> exact panel_tariff enc X _ L g _ _ _ _ _ _ _

end
end WMI.Search.Build.BandTwin

import WMI.SearchDynamicHeader

/-! The two interchangeable prologues surrounding native classification.
The post prologue retains the classifier's four pointers/count and the
trial frame, including the current caps. -/
namespace WMI.Search.Build.Rebase.DynamicLayout
open WMI.RAM WMI.Cost WMI.Search WMI.Packed.Rows WMI.Packed.Walk
open WMI.GX.Net.Lane WMI.PivotCache.Seed
variable {b r n a H h g : ℕ} {s t : State b}

def Keep (z : Reg) : Prop :=
  Trials.shield z ∨ z=90 ∨ z=91 ∨ z=220 ∨ z=222 ∨ z=223 ∨ z=225 ∨ z=52

def BeforeKeep (z : Reg) := Keep z ∧ z≠220 ∧ z≠222 ∧ z≠223

structure Input (s : State b) (r n a H h : ℕ) : Prop where
  rows : s.mem (word b 0)=word b r
  cols : s.mem (word b 1)=word b n
  archive : s.reg 165=word b a
  cap : s.reg 170=word b h
  image : s.mem (word b (laneAt r n))=word b H
  lanes : 2^H≤b
  bits : 1<b
  fit : 6*Cuts.total r<2^b

theorem shape_keep (x : Reg) (k : Keep x) : saves x shape=true := by
  unfold Keep Trials.shield at k
  rcases k with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem geo_keep (g : ℕ) (x : Reg) (k : Keep x) : saves x (geo g)=true := by
  have X := shape_keep x k
  have ep : saves x (panelGeom g)=true := by
    unfold Keep Trials.shield at k
    rcases k with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply panel_saved <;> decide
  have sa : saves x (block scalars)=true := by
    unfold Keep Trials.shield at k
    rcases k with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have ad : saves x (block addresses)=true := by
    unfold Keep Trials.shield at k
    rcases k with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simp [geo,saves,X,ep,sa,ad]

theorem pre_saved (g : ℕ) (x : Reg) (k : BeforeKeep x) : saves x (pre g)=true := by
  have X := geo_keep g x k.1
  simp [pre,prelude,block,saves,silent,X,k.2.1,k.2.2.1,k.2.2.2]

theorem post_saved (g : ℕ) (x : Reg) (k : Keep x) : saves x (post g)=true := by
  have X := geo_keep g x k
  have A : saves x (block postlude)=true := by
    unfold Keep Trials.shield at k
    rcases k with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simp [post,saves,X,A]

abbrev Keys (r n : ℕ) := cols r n
abbrev Window (b r n : ℕ) := Keys r n+b
def entry (b r n a g h : ℕ) := a+5+stride r (Keys r n) b (Window b r n) g*h

structure Prepared (t : State b) (r n a H g h : ℕ) : Prop where
  S : Shape t r n (a+5) H
  slab : t.reg 139=word b (PanelLease.slab (Window b r n) g)
  span : t.reg 140=word b (PanelLease.extent (Window b r n) g)
  G : Geometry t r (Keys r n) (Window b r n) g (a+5) h

theorem geo_exec (I : Input s r n a H h) (g : ℕ) :
    ∃ t, Exec (geo g) s (geoTicks r b g) t ∧ Prepared t r n a H g h ∧ t.mem=s.mem := by
  have hp : 5*r+1<2^b := by
    have j := I.fit
    have k := Cuts.enough r
    omega
  obtain ⟨u,E,S,mu,one⟩ := shape_exec I.rows I.cols I.archive I.image I.lanes
    (by have := I.fit;omega) hp I.bits
  obtain ⟨v,E₀,vS,vE,mv⟩ := panel_exact (g:=g) S.keys S.bits
  have S₀ : Shape v r n (a+5) H :=
    ⟨⟨(saved E₀ 131 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.rows,
        (saved E₀ 132 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.cols,
        (saved E₀ 130 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.keys,
        (saved E₀ 133 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.base⟩,
      (saved E₀ 38 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.height,
      (saved E₀ 39 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.total,
      (saved E₀ 135 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.planes,
      (saved E₀ 136 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.bits,
      (saved E₀ 137 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.lanes,
      (saved E₀ 138 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.depth,
      (saved E₀ 145 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans S.dyad⟩
  let w := execute scalars v
  let t := execute addresses w
  have O : v.reg 201=word b 1 :=
    (saved E₀ 201 (panel_saved g _ (by decide) (by decide) (by decide) (by decide) (by decide))).trans one
  have cap : w.reg 170=word b h := (saved E₀ 170 (panel_saved g _ (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans ((saved E 170 (shape_keep _ (.inl (.inr (.inr (.inr (.inl rfl))))))).trans I.cap)
  have G : Geometry t r (Keys r n) (Window b r n) g (a+5) h :=
    addresses_exact (scalars_exact S₀ O I.fit) vE S₀.base cap
  refine ⟨t,?_,⟨⟨⟨S₀.rows,S₀.cols,S₀.keys,S₀.base⟩,S₀.height,S₀.total,S₀.planes,S₀.bits,S₀.lanes,S₀.depth,S₀.dyad⟩,vS,vE,G⟩,mv.trans mu⟩
  rw [show geoTicks r b g=shapeTicks r b+((2*g+10)+(scalars.length+addresses.length)) by
    have hs : scalars.length=26:=rfl
    have ha : addresses.length=26:=rfl
    unfold geoTicks
    omega]
  exact .seq E (.seq E₀ (.seq (block_exec _ _) (block_exec _ _)))

structure Before (t : State b) (r n a g h : ℕ) : Prop where
  start : t.reg 220=word b (entry b r n a g h)
  header : t.reg 222=word b (entry b r n a g h+headerDelta r (Keys r n))
  stride : t.reg 223=word b (headerStride r (Keys r n) b)

structure After (t : State b) (r n a H g h : ℕ) : Prop extends Prepared t r n a H g h where
  start : t.reg 36=word b (entry b r n a g h+count r (Keys r n) b+dist r)
  step : t.reg 37=word b (step r (Keys r n) b (Window b r n) g)

theorem pre_exec (I : Input s r n a H h) (g : ℕ) :
    ∃ t, Exec (pre g) s (geoTicks r b g+3) t ∧ Before t r n a g h ∧ t.mem=s.mem ∧
      ∀ x, BeforeKeep x → t.reg x=s.reg x := by
  obtain ⟨v,E,P,mv⟩ := geo_exec I g
  let t := execute prelude v
  have et : Exec (pre g) s (geoTicks r b g+3) t := .seq E (block_exec _ _)
  refine ⟨t,et,⟨P.G.lo,?_,P.G.interval⟩,mv,fun x X=>saved et _ (pre_saved g x X)⟩
  change Bin.eval .add (v.reg 158) (v.reg 150)=_
  rw [P.G.lo,P.G.delta,wAdd,entry]

theorem post_exec (I : Input s r n a H h) (g : ℕ) :
    ∃ t, Exec (post g) s (geoTicks r b g+3) t ∧ After t r n a H g h ∧ t.mem=s.mem ∧
      ∀ x, Keep x → t.reg x=s.reg x := by
  obtain ⟨v,E,P,mv⟩ := geo_exec I g
  let t := execute postlude v
  have et : Exec (post g) s (geoTicks r b g+3) t := .seq E (block_exec _ _)
  refine ⟨t,et,⟨⟨⟨⟨P.S.rows,P.S.cols,P.S.keys,P.S.base⟩,P.S.height,P.S.total,P.S.planes,P.S.bits,P.S.lanes,P.S.depth,P.S.dyad⟩,
     P.slab,P.span,⟨⟨P.G.one,P.G.width,P.G.bits,P.G.delta,P.G.interval,P.G.count,P.G.mass,P.G.span⟩,P.G.dist,P.G.step,P.G.stride,P.G.lo⟩⟩,?_,P.G.step⟩,mv,fun x X=>saved et _ (post_saved g x X)⟩
  change Bin.eval .add (Bin.eval .add (v.reg 158) (v.reg 152)) (v.reg 155)=_
  rw [P.G.lo,P.G.count,P.G.dist,wAdd,wAdd,entry]

end WMI.Search.Build.Rebase.DynamicLayout


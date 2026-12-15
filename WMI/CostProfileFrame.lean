import WMI.CostProfileProducerNative

/-! Frame calculus for composing the gather, small elimination and
packed Schur-complement kernels. All frame addresses are physical. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.TensorPrune.Order
open WMI.Cost.Merge (Frame)
variable {F : Type} [Field F] {b q H i h work p0 bits src p d : ℕ}
variable {s t u : State b} {g : Layout} {W : Word b → Prop}

theorem CoreFrame.refl : CoreFrame s s g q H i h work := fun _ _ _ => rfl

theorem CoreFrame.trans (A : CoreFrame s t g q H i h work)
    (B : CoreFrame t u g q H i h work) : CoreFrame s u g q H i h work :=
  fun z h₁ h₂ => (B z h₁ h₂).trans (A z h₁ h₂)

theorem CoreFrame.grow {a : ℕ} (A : CoreFrame s t g q H i h work) (hle : work ≤ a) :
    CoreFrame s t g q H i h a := fun z h₁ h₂ => A z h₁ (by omega)

theorem CoreFrame.of_work {lo len : ℕ} (A : Frame s t lo len)
    (low : workAt g q H≤lo) (high : lo+len≤workAt g q H+work) :
    CoreFrame s t g q H i h work :=
  fun z _ h => A z (by omega)

theorem CoreFrame.of_image {lo len : ℕ} (A : Frame s t lo len)
    (low : imageAt g q H (2*i+1)≤lo)
    (high : lo+len ≤ imageAt g q H (2*i+1)+height h*rowWords g q) :
    CoreFrame s t g q H i h work :=
  fun z h _ => A z (by omega)

theorem CoreFrame.before (A : CoreFrame s t g q H i h work)
    (B : 2*i+1≤2*2^H) (z : Word b) (hz : z.val < imageAt g q H (2*i+1)) :
    t.mem z=s.mem z :=
  A z (.inl hz) (.inl (hz.trans_le (image_mono _ _ _ B)))

theorem CoreFrame.left_tape {e : F ≃ Fin q} {Y : Finset (Fin g.columns)}
    (C : AnyAllocation e g b bits p0 H) (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (A : CoreFrame s t g q H i h work)
    (T : WMI.Cost.Merge.OrderedTape s (g.out (2*i)) Y) (small : Y.card≤height h) :
    Nonempty (WMI.Cost.Merge.OrderedTape t (g.out (2*i)) Y) := by
  have fr : ResidualFrame s t g q H i h work := fun z _ ha hw => A z ha hw
  exact fr.leftTape C V T small

theorem CoreFrame.parent {e : F ≃ Fin q} {M : Matrix (Fin (height (h+1))) (Fin g.columns) F}
    (C : AnyAllocation e g b bits p0 H) (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (A : CoreFrame s t g q H i h work) (R : Resident e s g i src M) :
    Resident e t g i src M := by
  have Hm := C.margin
  have hw₀ : p0≤residualBase g := by unfold residualBase;omega
  have big : height (h+1)≤2^H := by
    have := V.base.geom.totalDepth
    rw [height_eq]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have out := V.owner.outside hw₀ big (show i<2*i+1 by omega)
  have cap := V.base.geom.childBound
  have vOwn := V.base.geom.own
  have hp := C.base.metaFit vOwn
  have hbefore : g.ptr i < imageAt g q H (2*i+1) := by
    have A := C.base.arena.sep
    have B := C.base.maskAfter
    have J := image_lo g q H (2*i+1)
    unfold Layout.ptr residualBase at *
    omega
  apply R.frame V.base.geom.srcFit.le
  intro z hz
  apply A.before cap.le
  rcases hz with hz|hz
  · rw [hz,word_exact hp];exact hbefore
  · exact hz.2.trans_le out

omit [Field F] in
theorem CoreFrame.watch (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (A : CoreFrame s t g q H i h work) (z : Word b) (hz : W z) :
    t.mem z=s.mem z :=
  A.before V.base.geom.childBound.le z (V.watches.before (by omega) z hz)

/-- The phase words and arbitrary observed live addresses are framed
by every core write, once its local scratch/image footprint is known. -/
theorem CoreFrame.keep {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (A : CoreFrame s t g q H i h work)
    (regs : ∀ z : Reg, 220≤z.val → z.val≤226 → t.reg z=s.reg z) :
    Keep W (p+1) s t := by
  have fr : ResidualFrame s t g q H i h work := fun z _ ha hw => A z ha hw
  exact fr.keep C V regs

end WMI.Cost.ProfileDriver


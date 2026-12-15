import WMI.CostProfileResidualBudget

/-! A reclaimable work arena disjoint from every resident matrix,
selected tape, live phase cell, and watched ancestor. The right image
uses its own heap-indexed slab. Its size is padded for indexing only,
not globally cleared. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q H i h p d p0 src bits : ℕ}
variable {s t : State b} {g : Layout} {W : Word b → Prop}

def residualBase (g : Layout) := g.mask+g.packets
def imagePitch (g : Layout) (q H : ℕ) := 2^H*rowWords g q+q
def imageAt (g : Layout) (q H i : ℕ) := residualBase g+i*imagePitch g q H
def workAt (g : Layout) (q H : ℕ) := imageAt g q H (2*2^H)

def Owner (g : Layout) (q H p0 i src rows : ℕ) : Prop :=
  src+rows*rowWords g q ≤ p0 ∨ ∃ j ≤ i, src=imageAt g q H j

def BankWatch (g : Layout) (q H i : ℕ) (W : Word b → Prop) : Prop :=
  ∀ z : Word b, W z →
    z.val < residualBase g ∨ ∃ j ≤ i, z.val < imageAt g q H j+imagePitch g q H

structure PlacedValid (g : Layout) (b q p0 H i h p d src : ℕ) (W : Word b → Prop) : Prop where
  base : AnyValid g b q p0 H i h p d src W
  owner : Owner g q H p0 i src (height h)
  watches : BankWatch g q H i W

structure ResidualRoom (g : Layout) (b q H work : ℕ) : Prop where
  fit : workAt g q H+work < 2^b

theorem image_advance (g : Layout) (q H j : ℕ) :
    imageAt g q H j+imagePitch g q H=imageAt g q H (j+1) := by
  unfold imageAt
  rw [Nat.add_mul,Nat.one_mul];omega

theorem image_mono (g : Layout) (q H : ℕ) {i j : ℕ} (h : i ≤ j) :
    imageAt g q H i ≤ imageAt g q H j := by
  unfold imageAt
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem image_lo (g : Layout) (q H i : ℕ) :
    residualBase g ≤ imageAt g q H i := Nat.le_add_right _ _

theorem BankWatch.before {dst : ℕ} (A : BankWatch g q H i W) (hn : i < dst)
    (a : Word b) (hW : W a) : a.val < imageAt g q H dst := by
  rcases A a hW with h | ⟨j,hj,hz⟩
  · exact h.trans_le (image_lo _ _ _ _)
  · rw [image_advance] at hz
    exact hz.trans_le (image_mono _ _ _ (by omega))

theorem BankWatch.grow {j : ℕ} (A : BankWatch g q H i W) (h : i ≤ j) :
    BankWatch g q H j W :=
  fun z hz => (A z hz).imp_right (fun ⟨k,hk,hw⟩ => ⟨k,hk.trans h,hw⟩)

theorem Owner.outside {dst rows : ℕ} (A : Owner g q H p0 i src rows)
    (pFit : p0 ≤ residualBase g) (hRows : rows ≤ 2^H) (hn : i < dst) :
    src+rows*rowWords g q ≤ imageAt g q H dst := by
  rcases A with h | ⟨j,hj,hs⟩
  · exact (h.trans pFit).trans (image_lo _ _ _ _)
  · rw [hs]
    have hM : rows*rowWords g q ≤ imagePitch g q H :=
      (Nat.mul_le_mul_right _ hRows).trans (Nat.le_add_right _ _)
    exact (Nat.add_le_add_left hM _).trans ((image_advance _ _ _ _).le.trans (image_mono _ _ _ (by omega)))

theorem PlacedValid.left {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W) :
    PlacedValid g b q p0 H (2*i) h (p+1) (d+1) src (keepParent g q i src (height (h+1)) W) := by
  have hb := V.base.geom.positive
  have hd : h+1 ≤ H := by have := V.base.geom.totalDepth;omega
  have hL : height (h+1) ≤ 2^H := by
    rw [height_eq]
    exact Nat.pow_le_pow_right (by decide) hd
  have hs : p0 ≤ residualBase g := by unfold residualBase;have := C.margin;omega
  have ho : g.ptr i < 2^b := C.base.metaFit V.base.geom.own
  have hOld : g.ptr i < residualBase g := by
    have hh := V.base.geom.own
    have hSep := C.base.arena.sep
    have hMask := C.base.maskAfter
    unfold Layout.ptr residualBase at *
    omega
  refine ⟨C.left V.base,?_,?_⟩
  · rcases V.owner with low | ⟨j,hj,eq⟩
    · have hh : height h ≤ height (h+1) := by simp [height]
      exact .inl ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hh) _).trans low)
    · exact .inr ⟨j,by omega,eq⟩
  · intro a hW
    rcases hW with hW | hW | hW
    · exact (V.watches.grow (show i ≤ 2*i by omega)) a hW
    · exact .inl (by rw [hW,word_exact ho]; exact hOld)
    · rcases V.owner with h | ⟨j,hj,eq⟩
      · exact .inl ((hW.2.trans_le h).trans_le hs)
      · refine .inr ⟨j,by omega,?_⟩
        rw [←eq]
        exact hW.2.trans_le (Nat.add_le_add_left
          ((Nat.mul_le_mul_right _ hL).trans (Nat.le_add_right _ _)) _)

theorem PlacedValid.right {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W)
    (R : ResidualRoom g b q H 0) :
    PlacedValid g b q p0 H (2*i+1) h (p+1) (d+1) (imageAt g q H (2*i+1))
      (keepLeft g i (height h) W) := by
  have dH : h ≤ H := by have := V.base.geom.totalDepth;omega
  have dL : height h ≤ 2^H := by
    rw [height_eq]
    exact Nat.pow_le_pow_right (by decide) dH
  have hA : 2*i+2 ≤ 2*2^H := V.base.geom.childBound
  have wk : workAt g q H < 2^b := by have := R.fit;omega
  have hdst : imageAt g q H (2*i+1)+height h*rowWords g q+q < 2^b := by
    refine lt_of_le_of_lt ?_ wk
    calc
      _ ≤ imageAt g q H (2*i+1)+imagePitch g q H := by
        unfold imagePitch
        have := Nat.mul_le_mul_right (rowWords g q) dL
        omega
      _ = imageAt g q H (2*i+2) := image_advance _ _ _ _
      _ ≤ _ := image_mono _ _ _ hA
  refine ⟨C.right V.base hdst (image_lo _ _ _ _),.inr ⟨2*i+1,le_rfl,rfl⟩,?_⟩
  intro z hz
  rcases hz with hz | hz
  · exact (V.watches.grow (show i ≤ 2*i+1 by omega)) z hz
  · have Hlo := C.base.tapeHi (j:=2*i) (show 2*i < 2*2^H by omega)
    unfold residualBase
    exact .inl (hz.2.trans_le (by omega))

def placedPolicy {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H) :
    Policy e g b bits (2^H) (2*2^H) where
  valid := fun i h p d src W => PlacedValid g b q p0 H i h p d src W
  arena := C.policy.arena
  half := C.policy.half
  cols := C.policy.cols
  scope := fun V => C.scope V.base
  left := fun V => V.left C

theorem placed_initial {e : F ≃ Fin q} (C : AnyAllocation e g b bits p0 H)
    (R : src+height H*rowWords g q=p0) :
    (placedPolicy C).valid 1 H p0 0 src (fun z => z.val < p0) := by
  refine ⟨C.initial R,.inl R.le,?_⟩
  intro z hz
  have := C.margin
  unfold residualBase
  exact .inl (by omega)

end WMI.Cost.ProfileDriver


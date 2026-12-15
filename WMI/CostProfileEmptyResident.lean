import WMI.CostProfileEmptyCopy

namespace WMI.Cost.ProfileDriver.Empty
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q H h i bits p0 p d src work : ℕ}
variable {s : State b} {g : Layout} {W : Word b → Prop}

def ticks (g : Layout) (q h : ℕ) := 7*(height h*rowWords g q)+5

theorem init_args (A : Addresses s g q H i h src) :
    CopyArgs (execute init s) (src+height h*rowWords g q) (imageAt g q H (2*i+1))
      (height h*rowWords g q) := by
  refine ⟨?_,A.target,?_,rfl⟩
  · change Bin.eval .add (s.reg 174) (Bin.eval .mul (s.reg 176) (s.reg 177)) = _
    rw [A.source,A.height,A.rowPitch,wMul,wAdd,height_eq]
  · change Bin.eval .mul (s.reg 176) (s.reg 177) = _
    rw [A.height,A.rowPitch,wMul,height_eq]

theorem bottom (e : F ≃ Fin q) (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W) (R : ResidualRoom g b q H work)
    (HH : Header g s) (A : Addresses s g q H i h src)
    (M : Matrix (Fin (height h+height h)) (Fin g.columns) F) (mat : PackedMat e s g src M) :
    ∃ t, Exec code s (ticks g q h) t ∧ Header g t ∧
      (∀ j : Reg, j.val<161 ∨ 165<j.val → t.reg j=s.reg j) ∧
      CoreFrame s t g q H i h work ∧ PackedMat e t g (imageAt g q H (2*i+1)) (bottom M) := by
  let u := execute init s
  have VA := C.scope V.base
  have sourceHi : p0≤residualBase g := by
    unfold residualBase
    have := C.margin
    omega
  have hRoot : height (h+1)≤2^H := VA.size
  have Ha := V.owner.outside sourceHi hRoot (show i<2*i+1 by omega)
  have hDis : (src+height h*rowWords g q)+height h*rowWords g q ≤ imageAt g q H (2*i+1) := by
    simpa [height,Nat.add_mul,Nat.add_assoc] using Ha
  have V' := V.right C (show ResidualRoom g b q H 0 from ⟨by have := R.fit;omega⟩)
  have hFit := V'.base.geom.srcFit
  obtain ⟨t,ht,hF,copy⟩ := copy_exec (init_args A) hDis hFit
  have run : Exec code s (ticks g q h) t := by
    rw [show ticks g q h=init.length+(7*(height h*rowWords g q)+1) by simp [ticks,init];omega]
    exact .seq (block_exec init s) ht
  have E (z : Reg) (hz : z.val<161 ∨ 165<z.val) : t.reg z=s.reg z :=
    Rows.saved run z (saved z hz)
  have Ht := HH.saved run (fun z hz => saved z (.inr (by omega)))
  refine ⟨t,run,Ht,E,CoreFrame.of_image hF le_rfl le_rfl,?_⟩
  intro row j hj lane hL hn sym
  let off := row.val*rowWords g q+j*q+(e sym).val
  have h1 : j*q+(e sym).val<rowWords g q := by
    have hl := Nat.mul_le_mul_right q (show j+1≤g.packets from hj)
    rw [Nat.succ_mul] at hl
    have := (e sym).isLt
    unfold rowWords
    omega
  have hl : off<height h*rowWords g q := by
    have hb := Nat.mul_le_mul_right (rowWords g q) (show row.val+1≤height h from row.isLt)
    rw [Nat.succ_mul] at hb
    unfold off
    omega
  unfold hit slot
  rw [wAdd,show imageAt g q H (2*i+1)+row.val*rowWords g q+j*q+(Image.codec e).index sym =
      imageAt g q H (2*i+1)+off by unfold off;change _+_+_+(e sym).val=_;omega]
  rw [copy _ hl]
  have source := mat (Fin.natAdd (height h) row) j hj lane hL hn sym
  unfold hit slot at source
  rw [wAdd] at source
  change (s.mem (word b (src+height h*rowWords g q+off))).val.testBit lane.val = true ↔ _
  rw [show src+height h*rowWords g q+off=
      src+(Fin.natAdd (height h) row).val*rowWords g q+j*q+(Image.codec e).index sym by
    have pos : (Fin.natAdd (height h) row).val=height h+row.val := rfl
    rw [pos]
    unfold off
    change src+height h*rowWords g q+(row.val*rowWords g q+j*q+(e sym).val)=
      src+(height h+row.val)*rowWords g q+j*q+(e sym).val
    ring]
  exact source

end WMI.Cost.ProfileDriver.Empty


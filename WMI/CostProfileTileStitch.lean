import WMI.CostProfileTileTail
import WMI.CostProfileFrame

/-! The native subtraction's strided addresses are derived from the
actual owned residual and packed product, including any one-past
pointer overhang. Its exact sparse footprint fits the right image. -/
namespace WMI.Cost.ProfileDriver.Tile
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
open WMI.Cost.Merge (Frame)
variable {F : Type} [Field F] {b q H h i p0 bits p d src j k ptr stride valid work : ℕ}
variable {s t : State b} {g : Layout} {W : Word b → Prop}

def leftBase (g : Layout) (q h src j : ℕ) := src+height h*rowWords g q+j*q
def dstBase (g : Layout) (q H i j : ℕ) := imageAt g q H (2*i+1)+j*q

structure Group (s : State b) (j k valid : ℕ) : Prop where
  offset : s.reg 180=word b j
  columns : s.reg 181=word b k
  tail : s.reg 182=word b valid

def stitch (q : ℕ) : List Op :=
  [.lit 88 q,.lit 89 1,.alu .mul 80 176 177,.alu .add 80 174 80,
   .alu .mul 82 180 88,.alu .add 80 80 82,.alu .add 82 171 82,
   .mov 81 149,.mov 83 177,.mov 84 150,.mov 85 177,.mov 86 176,.mov 87 181,
   .mov 94 182,.mov 95 234]

def post (e : F ≃ Fin q) : Cmd := .seq (block (stitch q)) (subTail e)

theorem stitched (A : Addresses s g q H i h src) (Hh : Header g s) (G : Group s j k valid)
    (P : s.reg 149=word b ptr) (D : s.reg 150=word b stride) :
    let u := execute (stitch q) s
    RectArgs u (leftBase g q h src j) ptr (dstBase g q H i j) (height h) k
      (rowWords g q) stride (rowWords g q) q ∧ TailArgs u valid g.lanes ∧ u.mem=s.mem := by
  refine ⟨⟨?_,P,?_,A.rowPitch,D,A.rowPitch,?_,G.columns,rfl,rfl⟩,⟨G.tail,Hh.lanes⟩,rfl⟩
  · change Bin.eval .add (Bin.eval .add (s.reg 174) (Bin.eval .mul (s.reg 176) (s.reg 177)))
      (Bin.eval .mul (s.reg 180) (word b q))=_
    rw [A.source,A.height,A.rowPitch,G.offset,wMul,wAdd,wMul,wAdd]
    unfold leftBase
    rw [height_eq]
  · change Bin.eval .add (s.reg 171) (Bin.eval .mul (s.reg 180) (word b q))=_
    rw [A.target,G.offset,wMul,wAdd]
    rfl
  · exact A.height.trans (congrArg (word b) (height_eq h).symm)

theorem frame_group (hg : j+k≤g.packets)
    (Hf : RectFrame s t (dstBase g q H i j) (height h) k (rowWords g q) q) :
    Frame s t (imageAt g q H (2*i+1)) (height h*rowWords g q) := by
  intro a ha
  apply Hf a
  intro m hm
  have Hm := Nat.mul_le_mul_right (rowWords g q) (Nat.succ_le_of_lt hm)
  have Hk := Nat.mul_le_mul_right q hg
  rw [Nat.succ_mul] at Hm
  rw [Nat.add_mul] at Hk
  unfold dstBase rowWords at *
  omega

theorem room_group (e : F ≃ Fin q) (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W) (R : ResidualRoom g b q H work)
    (hg : j+k≤g.packets) (hc : 0 < k) (hp : workAt g q H≤ptr)
    (hP : ptr+height h*stride≤2^b) (hr : k*q≤stride) :
    RectRoom b q (leftBase g q h src j) ptr (dstBase g q H i j) (height h) k
      (rowWords g q) stride (rowWords g q) ∧
      lastAt (dstBase g q H i j) k q+height h*rowWords g q≤2^b := by
  have G := C.scope V.base
  have idPos := G.positive
  have rowsPos : 0<height h := by rw [height_eq];exact Nat.two_pow_pos _
  have rowBound : height h+1≤2^H := by
    have hh := G.size
    simp only [height] at hh
    omega
  have hRW : j*q+k*q≤rowWords g q := by
    have Y := Nat.mul_le_mul_right q hg
    rw [Nat.add_mul] at Y
    exact Y
  have hwidth : rowWords g q ≤ imagePitch g q H := by
    unfold imagePitch
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos H)).trans (Nat.le_add_right _ _)
  have offsetPitch : j*q ≤ imagePitch g q H := by omega
  have idx := V.base.geom.childBound
  have beforeWork : imageAt g q H (2*i+1)+imagePitch g q H ≤ workAt g q H :=
    (image_advance _ _ _ _).le.trans (image_mono _ _ _ idx)
  have hWork : workAt g q H<2^b := by have := R.fit;omega
  have hEnd₀ : dstBase g q H i j+height h*rowWords g q ≤ workAt g q H := by
    have Y := Nat.mul_le_mul_right (rowWords g q) rowBound
    rw [Nat.add_mul,Nat.one_mul] at Y
    unfold dstBase imagePitch at *
    omega
  have hEnd₁ : lastAt (dstBase g q H i j) k q+height h*rowWords g q ≤ workAt g q H := by
    have Y := Nat.mul_le_mul_right (rowWords g q) rowBound
    rw [Nat.add_mul,Nat.one_mul] at Y
    have hd := Nat.mul_le_mul_right q (show k-1≤k by omega)
    unfold lastAt dstBase imagePitch at *
    omega
  have hEndL : leftBase g q h src j+height h*rowWords g q ≤ imageAt g q H (2*i+1) := by
    have leftEq : leftBase g q h src j+height h*rowWords g q =
        src+height (h+1)*rowWords g q+j*q := by unfold leftBase;simp only [height,Nat.add_mul];omega
    rw [leftEq]
    rcases V.owner with hOrig | ⟨owner,hOwner,eq⟩
    · have front := C.margin
      have hBefore : imageAt g q H 1 ≤ imageAt g q H (2*i+1) :=
        image_mono _ _ _ (by omega)
      refine le_trans ?_ hBefore
      unfold imageAt
      rw [Nat.one_mul]
      unfold residualBase
      omega
    · rw [eq]
      have S : height (h+1)*rowWords g q ≤ imagePitch g q H :=
        (Nat.mul_le_mul_right _ G.size).trans (Nat.le_add_right _ _)
      refine le_trans ?_ (image_mono _ _ _ (show owner+2≤2*i+1 by omega))
      unfold imageAt
      rw [show owner+2=owner+1+1 by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul]
      omega
  have dstLow : imageAt g q H (2*i+1)≤dstBase g q H i j := Nat.le_add_right _ _
  have kfit := C.base.maskFit
  have rowsFit : height h<2^b := by
    have HH := C.base.arena.ptrFit
    omega
  exact ⟨⟨hEndL.trans (dstLow.trans ((Nat.le_add_right _ _).trans (hEnd₀.trans hWork.le))),hP,hEnd₀.trans hWork.le,
    .inl (hEndL.trans dstLow),.inr (hEnd₀.trans hp),by omega,hr,by omega,by omega,rowsFit⟩,
    hEnd₁.trans hWork.le⟩

theorem post_exec (e : F ≃ Fin q) (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W) (R : ResidualRoom g b q H work)
    (Hh : Header g s) (A : Addresses s g q H i h src) (Ga : Group s j k valid)
    (P : s.reg 149=word b ptr) (D : s.reg 150=word b stride)
    (hg : j+k≤g.packets) (hc : 0 < k) (hp : workAt g q H≤ptr)
    (hP : ptr+height h*stride≤2^b) (hr : k*q≤stride) (hVL : valid≤g.lanes) :
    ∃ t, Exec (post e) s (15+subTailTicks e (height h) k) t ∧ CoreFrame s t g q H i h work ∧
      (∀ a : Reg, 98≤a.val ∧ a.val<239 ∨ 253<a.val → t.reg a=s.reg a) ∧
      (∀ m<height h, ∀ p<k, ∀ lane : Fin b, (p+1<k ∨ lane.val<valid) → ∀ x y : F,
        Enc (Image.codec e) s (word b (leftBase g q h src j+m*rowWords g q+p*q)) lane x →
        Enc (Image.codec e) s (word b (ptr+m*stride+p*q)) lane y →
        Enc (Image.codec e) t (word b (dstBase g q H i j+m*rowWords g q+p*q)) lane (x-y)) ∧
      ∀ m<height h, ∀ lane : Fin b, valid≤lane.val → lane.val<g.lanes →
        Enc (Image.codec e) t (word b (lastAt (dstBase g q H i j) k q+m*rowWords g q)) lane 0 := by
  let u := execute (stitch q) s
  obtain ⟨U,Ta,um⟩ := stitched A Hh Ga P D
  obtain ⟨G,Q⟩ := room_group e C V R hg hc hp hP hr
  obtain ⟨t,ht,hF,hV,hZ⟩ := subTail_exec e U G Ta hc hVL C.base.laneFit C.base.lanePos Q
  have FY := frame_group hg hF
  have FC : Frame s t (imageAt g q H (2*i+1)) (height h*rowWords g q) :=
    fun a ha => (FY a ha).trans (congrFun um a)
  refine ⟨t,.seq (block_exec (stitch q) s) ht,CoreFrame.of_image FC le_rfl le_rfl,?_,?_,hZ⟩
  · intro a ha
    have E (r : Reg) (hr : r.val≤95) : a≠r := fun eq => by rw [eq] at ha;omega
    have hu : u.reg a=s.reg a := by
      simp [u,stitch,Op.exec,State.put,
        E 80 (by decide),E 81 (by decide),E 82 (by decide),E 83 (by decide),
        E 84 (by decide),E 85 (by decide),E 86 (by decide),E 87 (by decide),
        E 88 (by decide),E 89 (by decide),E 94 (by decide),E 95 (by decide)]
    exact (Rows.saved ht a (subTail_saved e a ha)).trans hu
  · intro m hm p hp lane hL x y hx hy
    exact hV m hm p hp lane hL x y (by intro z;unfold hit;rw [um];exact hx z)
      (by intro z;unfold hit;rw [um];exact hy z)

end WMI.Cost.ProfileDriver.Tile


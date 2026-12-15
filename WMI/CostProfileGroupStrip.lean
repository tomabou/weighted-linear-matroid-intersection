import WMI.CostProfileGroupCursor

/-! Exact column strip presentation and frame used by the group loop.
All inactive lanes are specified as the actual encoded zero. -/
namespace WMI.Cost.ProfileDriver.Groups
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.TensorPrune.Order
open WMI.Cost.Merge (Frame)
variable {F : Type} [Field F] {b q H i h off len p0 src bits p d work : ℕ}
variable {s t : State b} {g : Layout} {W : Word b → Prop}

def stripValue (g : Layout) (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (row : Fin (height h)) (j lane : ℕ) : F :=
  if e : j*g.lanes+lane<g.columns then Y row ⟨_,e⟩ else 0

def Strip (e : F ≃ Fin q) (g : Layout) (H i h : ℕ) (Y : Matrix (Fin (height h)) (Fin g.columns) F)
    (s : State b) (off len : ℕ) :=
  ∀ row : Fin (height h), ∀ j : ℕ, off≤j → j<off+len →
    ∀ lane : Fin b, lane.val<g.lanes →
    Enc (Image.codec e) s (word b (imageAt g q H (2*i+1)+row.val*rowWords g q+j*q)) lane
      (stripValue g Y row j lane.val)

def GroupFrame (s t : State b) (g : Layout) (q H i h off len work : ℕ) :=
  ∀ a : Word b, (∀ j<height h,
    a.val<Tile.dstBase g q H i off+j*rowWords g q ∨
    Tile.dstBase g q H i off+j*rowWords g q+len*q≤a.val) →
    (a.val<workAt g q H ∨ workAt g q H+work≤a.val) → t.mem a=s.mem a

theorem GroupFrame.core (A : GroupFrame s t g q H i h off len work) (hk : off+len≤g.packets) :
    CoreFrame s t g q H i h work := by
  intro z hz hw
  apply A z _ hw
  intro j hj
  have hm := Nat.mul_le_mul_right (rowWords g q) (Nat.succ_le_of_lt hj)
  have Hk := Nat.mul_le_mul_right q hk
  rw [Nat.succ_mul] at hm
  rw [Nat.add_mul] at Hk
  unfold Tile.dstBase rowWords at *
  omega

theorem strip_frame (e : F ≃ Fin q) {Y : Matrix (Fin (height h)) (Fin g.columns) F}
    (A : Strip e g H i h Y s 0 off)
    (B : GroupFrame s t g q H i h off len work) (hP : off+len≤g.packets)
    (imageFit : imageAt g q H (2*i+1)+height h*rowWords g q≤workAt g q H)
    (workFit : workAt g q H<2^b) :
    Strip e g H i h Y t 0 off := by
  intro row j hLo hHi lane hL sym
  simp only [Nat.zero_add] at hHi
  let dst := imageAt g q H (2*i+1)
  let addr := dst+row.val*rowWords g q+j*q+(e sym).val
  have hj : j<g.packets := by omega
  have eq : slot (Image.codec e) (word b (dst+row.val*rowWords g q+j*q)) sym=word b addr := wAdd _ _
  have hf : addr < dst+(row.val+1)*rowWords g q := by
    have hp := Nat.mul_le_mul_right q (show j+1≤g.packets from hj)
    rw [Nat.add_mul,Nat.one_mul] at hp
    unfold addr rowWords
    rw [Nat.add_mul,Nat.one_mul]
    have := (e sym).isLt
    omega
  have hmax : addr<workAt g q H := hf.trans_le
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt row.isLt)) _).trans imageFit)
  have hfB : addr<2^b := hmax.trans workFit
  have Q (m : ℕ) (hm : m<height h) :
       addr < Tile.dstBase g q H i off+m*rowWords g q ∨
       Tile.dstBase g q H i off+m*rowWords g q+len*q≤addr := by
    by_cases hr : m<row.val
    · right
      have hw := Nat.mul_le_mul_right q hP
      have hr' := Nat.mul_le_mul_right (rowWords g q) (show m+1≤row.val by omega)
      simp only [Nat.add_mul,Nat.one_mul] at *
      unfold Tile.dstBase addr rowWords dst at *
      omega
    · by_cases he : m=row.val
      · left
        have hw := Nat.mul_le_mul_right q (show j+1≤off by omega)
        simp only [Nat.add_mul,Nat.one_mul] at hw
        have := (e sym).isLt
        unfold Tile.dstBase addr dst
        rw [he]
        omega
      · left
        have hr' := Nat.mul_le_mul_right (rowWords g q) (show row.val+1≤m by omega)
        unfold Tile.dstBase dst at *
        omega
  unfold hit
  rw [eq,B _ (fun m hm => by rw [word_exact hfB];exact Q m hm)
      (.inl (by rw [word_exact hfB];exact hmax)),←eq]
  exact A row j (by omega) (by omega) lane hL sym

theorem Strip.combine {e : F ≃ Fin q} {Y : Matrix (Fin (height h)) (Fin g.columns) F}
    (A : Strip e g H i h Y s 0 off) (B : Strip e g H i h Y s off len) :
    Strip e g H i h Y s 0 (off+len) := by
  intro row j hlo hhi lane hl
  by_cases hj : j<off
  · exact A row j hlo (by omega) lane hl
  · exact B row j (by omega) (by omega) lane hl

theorem Strip.finish {e : F ≃ Fin q} {Y : Matrix (Fin (height h)) (Fin g.columns) F}
    (A : Strip e g H i h Y s 0 g.packets) :
    PackedMat e s g (imageAt g q H (2*i+1)) Y := by
  intro row j hj lane hl hd
  have H := A row j (by omega) (by omega) lane hl
  simpa [stripValue,hd] using H

theorem sub_rect_physical (e : F ≃ Fin q) (C : AnyAllocation e g b bits p0 H)
    (V : PlacedValid g b q p0 H i (h+1) p d src W) (R : ResidualRoom g b q H work)
    (HH : Header g s) (A : Addresses s g q H i h src) {j k valid ptr stride : ℕ}
    (Ga : Tile.Group s j k valid) (P : s.reg 149=word b ptr) (D : s.reg 150=word b stride)
    (hg : j+k≤g.packets) (hc : 0 < k) (hp : workAt g q H≤ptr)
    (hP : ptr+height h*stride≤2^b) (hr : k*q≤stride) (hVL : valid≤g.lanes) :
    ∃ t, Exec (Tile.post e) s (15+Tile.subTailTicks e (height h) k) t ∧
      GroupFrame s t g q H i h j k work ∧
      (∀ m<height h, ∀ p<k, ∀ lane : Fin b, (p+1<k ∨ lane.val<valid) → ∀ x y : F,
        Enc (Image.codec e) s (word b (Tile.leftBase g q h src j+m*rowWords g q+p*q)) lane x →
        Enc (Image.codec e) s (word b (ptr+m*stride+p*q)) lane y →
        Enc (Image.codec e) t (word b (Tile.dstBase g q H i j+m*rowWords g q+p*q)) lane (x-y)) ∧
      ∀ m<height h, ∀ lane : Fin b, valid≤lane.val → lane.val<g.lanes →
        Enc (Image.codec e) t (word b (Tile.lastAt (Tile.dstBase g q H i j) k q+m*rowWords g q)) lane 0 := by
  obtain ⟨U,Ta,um⟩ := Tile.stitched A HH Ga P D
  obtain ⟨G,Q⟩ := Tile.room_group e C V R hg hc hp hP hr
  obtain ⟨t,ht,hF,hV,hZ⟩ := Tile.subTail_exec e U G Ta hc hVL C.base.laneFit C.base.lanePos Q
  refine ⟨t,.seq (block_exec (Tile.stitch q) s) ht,?_,?_,hZ⟩
  · intro z hz _
    exact (hF z hz).trans (congrFun um z)
  · intro m hm p hp lane hL x y hx hy
    exact hV m hm p hp lane hL x y
      (by intro z;unfold hit;rw [um];exact hx z)
      (by intro z;unfold hit;rw [um];exact hy z)

end WMI.Cost.ProfileDriver.Groups


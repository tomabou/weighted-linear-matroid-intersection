import WMI.CostProfileZeroResident

/-! Instantiate the recursive profile's spatial policy for the physical
heap arenas. Descendants borrow the top view but write only their own
metadata/output tapes; descendant calls protect live ancestor inputs
and prior left tapes. -/
namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q bits p0 H i h p d src : ℕ} {g : Layout}
variable {W : Word b → Prop}

def Below (i h j : ℕ) := ∃ d ≤ h, i*2^d≤j ∧ j<(i+1)*2^d

theorem Below.self (i h : ℕ) : Below i h i := by
  exact ⟨0,by omega,by simp,by simp⟩

theorem Below.index_le {i h j : ℕ} (B : Below i h j) : i≤j := by
  obtain ⟨d,hd,lo,hi⟩ := B
  exact (Nat.le_mul_of_pos_right i (Nat.two_pow_pos d)).trans lo

theorem Below.left {i h j : ℕ} (B : Below (2*i) h j) : Below i (h+1) j := by
  obtain ⟨d,hd,lo,hi⟩ := B
  refine ⟨d+1,by omega,?_,?_⟩
  · rw [Nat.pow_succ,show i*(2^d*2)=2*i*2^d by ring]
    exact lo
  · rw [Nat.pow_succ,show (i+1)*(2^d*2)=(2*i+2)*2^d by ring]
    exact hi.trans_le (Nat.mul_le_mul_right _ (by omega))

theorem Below.right {i h j : ℕ} (B : Below (2*i+1) h j) : Below i (h+1) j := by
  obtain ⟨d,hd,lo,hi⟩ := B
  refine ⟨d+1,by omega,?_,?_⟩
  · rw [Nat.pow_succ,show i*(2^d*2)=2*i*2^d by ring]
    exact (Nat.mul_le_mul_right _ (by omega)).trans lo
  · rw [Nat.pow_succ,show (i+1)*(2^d*2)=(2*i+1+1)*2^d by ring]
    exact hi

structure Allocation (e : F ≃ Fin q) (g : Layout) (b bits p0 H : ℕ) : Prop where
  arena : Arena g b (2^H) (2*2^H)
  stack : g.metadata=p0+H
  maskAfter : g.tapes+2*2^H*g.slots≤g.mask
  maskFit : g.mask+g.packets<2^b
  enough : g.columns≤g.packets*g.lanes
  colsFit : g.columns<2^b
  size : 1<b
  half : g.half=2^bits
  halfFit : 2^bits<b
  halfCover : b≤2^bits*2
  lanePos : 0 < g.lanes
  laneFit : g.lanes≤b
  encZero : (e 0).val=0

structure Valid (g : Layout) (b q p0 H i h p d src : ℕ) (W : Word b → Prop) : Prop where
  stack : p=p0+d
  totalDepth : h+d=H
  positive : 0 < i
  index : i<2^(d+1)
  srcFit : src+height h*rowWords g q<2^b
  srcBand : src+height h*rowWords g q≤p0 ∨ g.mask+g.packets≤src
  stackWatch : WatchApart W p h
  maskWatch : ∀ a : Word b, W a → a.val<g.mask ∨ g.mask+g.packets≤a.val
  metaWatch : ∀ j, Below i h j → i<j → ¬ W (word b (g.ptr j))
  tapeWatch : ∀ j, Below i h j → ∀ a : Word b, W a → ¬ tapeBand g j (2^H) a

theorem Valid.bound (A : Valid g b q p0 H i h p d src W) :
    (i+1)*2^h ≤ 2*2^H := by
  have hi := Nat.mul_le_mul_right (2^h) (show i+1≤2^(d+1) from A.index)
  calc
    _ ≤ 2^(d+1)*2^h := hi
    _ = 2*2^H := by rw [←Nat.pow_add,show d+1+h=H+1 by have := A.totalDepth;omega,Nat.pow_succ,Nat.mul_comm]

theorem Valid.own (A : Valid g b q p0 H i h p d src W) : i<2*2^H := by
  exact (Nat.lt_succ_self _).trans_le ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)).trans A.bound)

theorem Valid.childBound (A : Valid g b q p0 H i (h+1) p d src W) : 2*i+1<2*2^H := by
  have B := A.bound
  have hm := (Nat.mul_le_mul_left (i+1) (show 2≤2^(h+1) by
    rw [Nat.pow_succ];have := Nat.two_pow_pos h;omega)).trans B
  rw [Nat.mul_two] at hm
  omega

theorem Allocation.tapeLo {e : F ≃ Fin q} (C : Allocation e g b bits p0 H) (j : ℕ) :
    g.metadata+2*2^H≤g.out j := by
  have := C.arena.sep
  unfold Layout.out
  omega

theorem Allocation.tapeHi {e : F ≃ Fin q} (C : Allocation e g b bits p0 H) {j : ℕ}
    (hj : j<2*2^H) : g.out j+2^H+1≤g.mask := by
  have hc := C.arena.pitch
  have hx := C.maskAfter
  have hum := Nat.mul_le_mul_right g.slots (show j+1≤2*2^H from hj)
  rw [Nat.succ_mul] at hum
  unfold Layout.out
  omega

theorem Allocation.metaFit {e : F ≃ Fin q} (C : Allocation e g b bits p0 H) {j : ℕ}
    (a : j<2*2^H) : g.ptr j<2^b := by
  have := C.arena.ptrFit
  unfold Layout.ptr
  omega

theorem Allocation.scope {e : F ≃ Fin q} (C : Allocation e g b bits p0 H)
    (V : Valid g b q p0 H i h p d src W) : Scope e g b bits (2^H) (2*2^H) i h p d src W := by
  have arb := C.arena.ptrFit
  have hs := C.stack
  have vp := V.stack
  have vh := V.totalDepth
  have he := C.maskFit
  have ht := C.maskAfter
  have hM := C.arena.sep
  have hbound := V.bound.trans (show 2*2^H≤2^b by omega)
  have hL : height h≤2^H := by rw [height_eq];exact Nat.pow_le_pow_right (by decide) (by omega)
  have w0 : 1<2^b := Nat.one_lt_two_pow (by have := C.size;omega)
  refine ⟨⟨hbound,by omega,by omega,by omega,C.size⟩,V.positive,V.bound,V.own,hL,
    by omega,by omega,by have := C.tapeLo i;omega,V.srcFit.le,?_,?_,V.stackWatch,?_,?_,?_,?_⟩
  · have := V.srcBand
    omega
  · have := V.srcBand
    omega
  · intro hp a wa
    have H2 : Below i h (2*i) := by
      refine ⟨1,by omega,?_,?_⟩
      · simp [Nat.mul_comm]
      · simp only [Nat.pow_one,Nat.mul_two];omega
    have hj : 2*i<2*2^H := by
      have H3 := (Nat.mul_le_mul_left (i+1) (show 2≤2^h by
        exact Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hp)).trans V.bound
      rw [Nat.mul_two] at H3
      omega
    intro eq
    have E : a=word b (g.ptr (2*i)) := Fin.ext (by rw [eq,word_exact (C.metaFit hj)])
    exact V.metaWatch _ H2 (by have := V.positive;omega) (E ▸ wa)
  · intro hp a wa
    have e := V.tapeWatch _ (Below.self i h) a wa
    unfold tapeBand at e
    omega
  · intro hz a wa
    have e := V.tapeWatch _ (Below.self i h) a wa
    have hcap : 1≤2^H := Nat.one_le_two_pow
    unfold tapeBand at e
    exact ⟨V.maskWatch _ wa,by omega⟩
  · intro hh
    have hcap : 1≤2^H := Nat.one_le_two_pow
    have hord := C.arena.out_room (i:=i) (j:=1) V.own hcap
    have hma : WMI.Cost.Leaf.Mask.Room b (src+(e 0).val) g.mask g.columns g.packets q g.lanes := by
      have hfi := V.srcFit
      have hn := V.srcBand
      rw [hh,height,rowWords] at hfi hn
      rw [C.encZero,Nat.add_zero]
      refine ⟨?_,by omega,C.maskFit,C.colsFit,C.laneFit,(Nat.zero_le _).trans_lt (e 0).isLt,w0⟩
      unfold WMI.Cost.Merge.Apart
      omega
    exact ⟨hma,C.enough,C.lanePos,C.size,C.halfFit,C.halfCover,by omega⟩

end WMI.Cost.ProfileDriver


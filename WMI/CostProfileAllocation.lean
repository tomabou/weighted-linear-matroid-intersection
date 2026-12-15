import WMI.CostProfileGeometry

namespace WMI.Cost.ProfileDriver
open WMI.RAM WMI.TensorPrune.Order
variable {F : Type} [Field F] {b q bits p0 H i h p d src : ℕ} {g : Layout}
variable {W : Word b → Prop}

theorem Below.within {j : ℕ} (B : Below i h j) (V : Valid g b q p0 H i h p d src W) :
    j<2*2^H := by
  obtain ⟨e,he,hlo,hhi⟩ := B
  exact hhi.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)).trans V.bound)

theorem Allocation.left {e : F ≃ Fin q} (C : Allocation e g b bits p0 H)
    (V : Valid g b q p0 H i (h+1) p d src W) :
    Valid g b q p0 H (2*i) h (p+1) (d+1) src (keepParent g q i src (height (h+1)) W) := by
  have hp := V.stack
  have hh := V.totalDepth
  have hs := C.stack
  have sep := C.arena.sep
  have hm := C.maskAfter
  have hj := V.positive
  have hi := V.index
  have cap := V.childBound
  have hiOld := C.metaFit V.own
  have shrink : src+height h*rowWords g q ≤ src+height (h+1)*rowWords g q := by
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul_right _ (by simp [height])
  have sourceFit := shrink.trans_lt V.srcFit
  have sourceLow := V.srcBand
  refine ⟨by omega,by omega,by omega,?_,sourceFit,by omega,?_,?_,?_,?_⟩
  · rw [Nat.pow_succ]
    omega
  · intro z hz
    rcases hz with hz | hz | hz
    · exact V.stackWatch.child _ hz
    · rw [hz,word_exact hiOld]
      unfold Layout.ptr
      omega
    · unfold matrixBand at hz
      omega
  · intro z hz
    rcases hz with hz | hz | hz
    · exact V.maskWatch z hz
    · rw [hz,word_exact hiOld]
      have hn := V.own
      unfold Layout.ptr
      omega
    · unfold matrixBand at hz
      omega
  · intro j B hD hW
    have BJ := B.left
    have jFit := C.metaFit (BJ.within V)
    have jBig : i<j := by omega
    rcases hW with hW | hW | hW
    · exact V.metaWatch j BJ jBig hW
    · have he := congrArg Fin.val hW
      rw [word_exact jFit,word_exact hiOld] at he
      unfold Layout.ptr at he
      omega
    · have hn := BJ.within V
      unfold matrixBand at hW
      rw [word_exact jFit] at hW
      unfold Layout.ptr at hW
      omega
  · intro j B z hz hz'
    have BJ := B.left
    have jFit := BJ.within V
    rcases hz with hz | hz | hz
    · exact V.tapeWatch j BJ z hz hz'
    · have hL := C.tapeLo j
      have hI := V.own
      unfold tapeBand at hz'
      rw [hz,word_exact hiOld] at hz'
      unfold Layout.ptr at hz'
      omega
    · have hL := C.tapeLo j
      have hR := C.tapeHi jFit
      unfold matrixBand at hz
      unfold tapeBand at hz'
      omega

theorem Allocation.right {e : F ≃ Fin q} {dst : ℕ} (C : Allocation e g b bits p0 H)
    (V : Valid g b q p0 H i (h+1) p d src W)
    (srcFit : dst+height h*rowWords g q<2^b) (srcLo : g.mask+g.packets≤dst) :
    Valid g b q p0 H (2*i+1) h (p+1) (d+1) dst (keepLeft g i (height h) W) := by
  have hp := V.stack
  have hh := V.totalDepth
  have hs := C.stack
  have sep := C.arena.sep
  have hm := C.maskAfter
  have hj := V.positive
  have hi := V.index
  have cap := V.childBound
  have leftLo := C.tapeLo (2*i)
  have leftHi := C.tapeHi (j:=2*i) (by omega : 2*i<2*2^H)
  have Hpow : height h≤2^H := by rw [height_eq];exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega,by omega,by omega,?_,srcFit,.inr srcLo,?_,?_,?_,?_⟩
  · rw [Nat.pow_succ]
    omega
  · intro z hz
    rcases hz with hz | hz
    · exact V.stackWatch.child z hz
    · unfold tapeBand at hz
      omega
  · intro z hz
    rcases hz with hz | hz
    · exact V.maskWatch z hz
    · unfold tapeBand at hz
      omega
  · intro j B hD hW
    have BJ := B.right
    have jFit := C.metaFit (BJ.within V)
    have jBig : i<j := by omega
    rcases hW with hW | hW
    · exact V.metaWatch j BJ jBig hW
    · have hn := BJ.within V
      unfold tapeBand at hW
      rw [word_exact jFit] at hW
      unfold Layout.ptr at hW
      omega
  · intro j B z hz hz'
    have BJ := B.right
    rcases hz with hz | hz
    · exact V.tapeWatch j BJ z hz hz'
    · have jBig : 2*i+1≤j := B.index_le
      have hM := Nat.mul_le_mul_right g.slots (show 2*i+1≤j from jBig)
      rw [Nat.add_mul,Nat.one_mul] at hM
      have hP := C.arena.pitch
      unfold tapeBand Layout.out at *
      omega

def Allocation.policy {e : F ≃ Fin q} (C : Allocation e g b bits p0 H) :
    Policy e g b bits (2^H) (2*2^H) where
  valid := fun i h p d src W => Valid g b q p0 H i h p d src W
  arena := C.arena
  half := C.half
  cols := C.colsFit.le
  scope := C.scope
  left := C.left

/-- At cold start the protected prefix includes the complete original
input and radix order tapes and contains none of the new arenas. -/
theorem Allocation.initial {e : F ≃ Fin q} (C : Allocation e g b bits p0 H)
    (fit : src+height H*rowWords g q=p0) :
    C.policy.valid 1 H p0 0 src (fun z => z.val<p0) := by
  have hs := C.stack
  have hbox := C.arena.ptrFit
  have hMask := C.maskAfter
  have hsep := C.arena.sep
  refine ⟨rfl,by omega,by decide,by decide,by omega,.inl fit.le,
    fun _ h => .inl h,?_,?_,?_⟩
  · intro z hz
    exact .inl (by omega)
  · intro j hj hD hW
    obtain ⟨l,hl,_,hb⟩ := hj
    have bound : j<2*2^H :=
      hb.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hl))
    rw [word_exact (C.metaFit bound)] at hW
    unfold Layout.ptr at hW
    omega
  · intro j hj a hW ht
    have := C.tapeLo j
    unfold tapeBand at ht
    omega

end WMI.Cost.ProfileDriver


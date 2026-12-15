import WMI.SearchNumericFlexibleInstall
import WMI.PackedTileFamily

/-! A truly tiled runtime multiplication satisfies the ordinary left
crossing contract by semantic register preservation, rather than
pretending that the program never temporarily uses caller registers. -/
namespace WMI.Search.Gather.Numeric.Flexible
open WMI.RAM WMI.Packed WMI.Contract
open WMI.Search.Gather.Numeric
noncomputable section
variable {F : Type} [Field F] {q g : ℕ}

theorem tiled_kernel (e : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ (inner : Cmd) (lease : ℕ) (time : ℝ), 0<time ∧
      ∀ shift : ℕ, ∃ cw : ℕ, 0<cw ∧
      ∀ {T : Warp} {N b a k w : ℕ},
        let bank := a*k+k*w
        Tile.WholeInput N g a k w bank 0 (a*k) →
        Tile.cap a w≤N+2 → T.lease≤(N+2)^shift → T.lease<2^b →
        wordBits cw N≤b →
        Kernel inner e b N lease T a k w (time*(1+Tile.work a k w η)) := by
  obtain ⟨inner,lease,time,positive,body⟩ := Tile.tiled_accelerated e g hη
  refine ⟨inner,lease,time,positive,?_⟩
  intro shift
  obtain ⟨cw,pos,K⟩ := body shift
  refine ⟨cw,pos,?_⟩
  intro T N b a k w bank dims capFit shiftFit address width s A
  have core := K (N:=N) dims capFit
    (by rw [word_exact address];exact shiftFit) width A
  obtain ⟨_,t,n,ptr,step,E,_,fee,Q⟩ := core
  exact ⟨t,n,ptr,step,E,fee,Q⟩

end
end WMI.Search.Gather.Numeric.Flexible

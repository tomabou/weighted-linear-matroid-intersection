import WMI.PackedTileFamily
import WMI.SearchTallMultiply

/-! Uniform actual implementation of the tall search's local product.
The work license bounds the input dimensions/offsets only; it does not
assume the one-tile aspect inequality. -/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Contract
noncomputable section
variable {F : Type} [Field F] {q g : ℕ}

theorem tiled_recipe (e : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ (inner : Cmd) (lease : ℕ) (time : ℝ), 0<time ∧
      ∀ shift : ℕ, ∃ cw : ℕ, 0<cw ∧
      ∀ {T : Config} {N b a k y H : ℕ},
        let w := Rows.parts a (2^H)
        let bank := y*k+k*w
        Tile.WholeInput N g y k w bank 0 (y*k) →
        Tile.cap y w≤N+2 → T.lease≤(N+2)^shift → T.lease<2^b →
        wordBits cw N≤b →
        Recipe inner e T b ((N+2)^lease) a k y H
          (time*(1+Tile.work y k w η)) := by
  obtain ⟨inner,lease,time,positive,body⟩ := Tile.tiled_accelerated e g hη
  refine ⟨inner,lease,time,positive,?_⟩
  intro shift
  obtain ⟨cw,pos,K⟩ := body shift
  refine ⟨cw,pos,?_⟩
  intro T N b a k y H w bank dims capFit shiftFit address width s A
  have core := K (N:=N) dims capFit
    (by rw [word_exact address];exact shiftFit) width A
  obtain ⟨_,t,n,ptr,step,E,_,fee,Q⟩ := core
  exact ⟨t,n,ptr,step,E,fee,Q⟩

end
end WMI.Search.Gather.Tall

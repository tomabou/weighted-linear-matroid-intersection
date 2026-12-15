import WMI.PackedTileNative
import WMI.PackedTilePlacement
import WMI.PackedTileRate

/-! Uniform accelerated rectangular product. The native program is fixed
before input dimensions are known. Its word width can accommodate every
poly-bounded caller location without postulating a numerical oracle. -/
namespace WMI.Packed.Tile
open WMI.RAM WMI.Contract
noncomputable section
variable {F : Type} [Field F] {q g : ℕ} {enc : F ≃ Fin q} {η : ℝ}

def TiledFamily (e : F ≃ Fin q) (g : ℕ) (η : ℝ) : Prop :=
  ∃ (cmd : Cmd) (space : ℕ) (time : ℝ), 0<time ∧
      ∀ shift : ℕ, ∃ cw : ℕ, 0<cw ∧
      ∀ {N b p k w bank X Y capIn : ℕ} {s : State b} {off : Word b},
        WholeInput N g p k w bank X Y → cap p w≤N+2 → off.val≤(N+2)^shift →
        wordBits cw N≤b → Call.Args s off bank capIn X Y p k w →
        legalCode b (compile cmd) ∧
        ∃ t n ptr step, Exec cmd s n t ∧ RAM.run (compile cmd) (n+1) (word b 0) s=some t ∧
          ((n+1:ℕ):ℝ)≤time*(1+work p k w η) ∧
          Call.Product e s t off ((N+2)^space) X Y p k w ptr step

private theorem texts {b : ℕ} (inner : Cmd) (h : legalCode b (compile (native enc inner))) :
    (native enc inner).span<2^b ∧ (Zero.code enc).span<2^b ∧ (accumulateCode enc inner).span<2^b := by
  have H := h.1
  rw [compile_length] at H
  refine ⟨by omega,?_,?_⟩
  · unfold native at H
    simp only [Cmd.span] at H
    omega
  · unfold native runBody stack columns history Axis.sweep issue at H
    simp only [Cmd.span] at H
    omega

theorem tiled_family (H : Routed enc g (2+η)) (hη : 0≤η) : TiledFamily enc g η := by
  obtain ⟨inner,core,T,hT,high,route⟩ := H
  let c := native enc inner
  refine ⟨c,resultExponent q g core,multiplier q T,?_,?_⟩
  · unfold multiplier tileConstant
    positivity
  intro shift
  obtain ⟨cw,pos,R⟩ := route shift
  let wordK := cw+RankOne.factor q (placementDegree q g core shift) (compile c)
  refine ⟨wordK,by unfold wordK;omega,?_⟩
  intro N b p k w bank X Y capIn s off D capFit offset width args
  obtain ⟨legal,placement,numerical⟩ := R (compile c) N b p k w bank X Y off.val D offset width
  obtain ⟨frontText,zeroText,tileText⟩ := texts inner legal
  have big : 1<2^b := by
    have h : (1:ℕ)≤b := placement.width
    exact (show 1<2^1 by decide).trans_le (Nat.pow_le_pow_right (by decide) h)
  obtain ⟨t,n,E,clock,prod⟩ :=
    native_exec args high (fun pos => numerical pos capFit) placement.room (result_lease (q:=q) D)
      placement.outerFit placement.countFit placement.squareFit placement.leftStrideFit
      placement.rightStrideFit big (by linarith) zeroText tileText
  have exactFee : nativeFee q p k w (TileFee q (cap p w) (2+η) T)+1=nativeBudget q p k w η T := by
    unfold nativeFee nativeBudget nativeExtra Zero.ticks TileFee quota tileConstant
    omega
  have cnt : n+1≤nativeBudget q p k w η T := by
    rw [←exactFee]
    exact Nat.add_le_add_right clock 1
  have cr : ((n+1:ℕ):ℝ) ≤ (nativeBudget q p k w η T:ℕ) := by exact_mod_cast cnt
  exact ⟨legal,t,n,_,_,E,E.run_compile frontText,cr.trans (native_rate (q:=q) hT.le hη),prod⟩

theorem tiled_accelerated (e : F ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0<η) : TiledFamily e g η := by
  have H := accelerated_route e g (show 0<2*η by positivity)
  rw [show 2+2*η/2=2+η by ring] at H
  exact tiled_family H hη.le

end
end WMI.Packed.Tile

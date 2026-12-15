import WMI.SearchClinicReady
import WMI.SearchPanelResources
import WMI.SearchDynamicQueue
import WMI.SearchClinicCapacity
import WMI.SearchPreflightWidth
import WMI.SearchPriceWidthThreshold

/-! One size-uniform multiplication implementation and one lease
configuration serve both physical search orientations and both
original/retained grounds. The displacement requirement is certified
from the last actual used word, not from the high-half journal. -/
namespace WMI.Search.Build.Band.Clinic
open WMI.RAM WMI.Contract WMI.Cost WMI.Search WMI.Search.Cut WMI.Search.Build.Rebase
open WMI.Search.Build.Rebase.DynamicLayout
open WMI.GX WMI.GX.Net WMI.Packed WMI.Search.Gather
open WMI.PivotCache.Seed
noncomputable section
variable {F : Type} [Field F] {q r n b H g e exp cw y yBound minBox : ℕ}
variable {enc : F ≃ Fin q} {mul : Cmd} {time η : ℝ}

theorem radix_width (w : 16≤cw) (bits : wordBits cw (cols r n+b)≤b) :
    Radix.baseBits (2*cols r n)*8≤b := by
  have bits' : wordBits 16 (cols r n+b)≤b := (Nat.mul_le_mul_right _ w).trans bits
  rw [Nat.mul_comm]
  exact DynamicLayout.radix_width (Nat.le_add_right _ _) bits'

theorem layout_exp {E F₀ F₁ : Type} [DecidableEq E] [DecidableEq F]
    {D₀ D₁ : Matrix (Fin r) E F} {c : Scale D₀ D₁} {A : Priority.Stage c F₀ F₁}
    (X : BandTwin.Shape A n) (hb : 2^H≤b) (keys : ℕ→ℕ) (hist : Bool→ℕ)
    (hr : 0<r) (hn : r≤n) (hy : 1≤y) (up : y≤yBound) {cap : ℕ} (hc : cap≤r) :
    let base := (n+2)^y+3*r+5
    let D := BandTwin.layout X enc hb g base keys hist time η
    (D.mobile base cap).out (D.start base cap)≤(cols r n+b+2)^degree g yBound := by
  intro base D
  let N := cols r n+b
  have kN : n≤N := by unfold N WMI.PivotCache.Seed.cols;omega
  have CN : cols r n≤N := Nat.le_add_right _ _
  have bN : b≤N := Nat.le_add_left _ _
  have ext : D.extent=DynamicLayout.extent r (cols r n) b N g :=
    extent_eq _ _ _ _ _ _ _
  have stride_eq : D.stride=stride r (cols r n) b N g := rfl
  rw [mobile_out,ext,stride_eq]
  have P := polynomial_displacement (base:=base) (g:=g) hr hn kN CN bN hy hc le_rfl
  have deg : degree g y≤degree g yBound := by
    unfold degree
    exact Nat.add_le_add_right (max_le_max le_rfl (Nat.add_le_add_right up _)) _
  exact P.trans (Nat.pow_le_pow_right (by omega : 0<N+2) deg)

/-- Static inputs to the two uses of the same native tiler. In
particular `extra` may include the finite lengths of other commands
chosen from the tiler and geometry, before the word factor is fixed. -/
structure UniformKit (enc : F ≃ Fin q) (η : ℝ) (yBound minBox : ℕ)
    (extra : ℕ→Cmd→ℕ) (mul : Cmd) (g e exp cw : ℕ) (time : ℝ) : Prop where
  time_pos : 0<time
  box : minBox≤g
  lease : q+8≤e
  nesting : e≤g
  bound : exp=degree g yBound
  width_queue : exp+2≤cw
  width_radix : 16≤cw
  width_text : extra g mul≤cw
  kit : ∀ {r n b : ℕ}, 0<r → r≤n → wordBits cw (cols r n+b)≤b →
    Kit enc mul g e exp cw r n b time η

theorem uniform_kit (enc : F ≃ Fin q) (positive : 0<η) (yBound minBox : ℕ) (extra : ℕ→Cmd→ℕ) :
    ∃ (mul : Cmd) (g e exp cw : ℕ) (time : ℝ),
      UniformKit enc η yBound minBox extra mul g e exp cw time := by
  obtain ⟨mul,e,time,leE,ht,family⟩ := PanelLease.family enc positive
  let g := max e minBox
  let exp := degree g yBound
  obtain ⟨cwRaw,_,M⟩ := family exp
  let cw := cwRaw+exp+16+(Numeric.product false enc mul).span+extra g mul+1
  refine ⟨mul,g,e,exp,cw,time,ht,le_max_right _ _,leE,le_max_left _ _,rfl,
    ?_,?_,?_,?_⟩
  · unfold cw;omega
  · unfold cw;omega
  · unfold cw;omega
  · intro r n b _ _ width
    have C : cw≤b := (Nat.le_mul_of_pos_right _ (by omega : 0<(cols r n+b+2).log2+1)).trans width
    have c : 1<b := by unfold cw at C;omega
    have text : (Numeric.product false enc mul).span<2^b := by
      have L : (Numeric.product false enc mul).span<b := by unfold cw at C;omega
      exact L.trans (Nat.lt_two_pow_self (n:=b))
    have space : (cols r n+b+2)^e≤PanelLease.slab (cols r n+b) g :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have field : 0<q := (Nat.zero_le (enc 0).val).trans_lt (enc 0).isLt
    refine ⟨?_,PanelLease.Sizes.of field (Nat.le_add_left _ _) c (leE.trans (le_max_left _ _)),
      PanelLease.Sizes.of field (Nat.le_add_left _ _) c leE,space,text,width,?_⟩
    · intro p k w N b base up s hp hk hw disp bag bits args
      have L : cwRaw≤cw := by unfold cw;omega
      refine M hp hk hw disp bag ?_ args
      exact (Nat.mul_le_mul_right _ L).trans bits
    · have B : 5≤b := by unfold cw at C;omega
      exact (by decide : 30<2^5).trans_le (Nat.pow_le_pow_right (by decide) B)

theorem UniformKit.queue (U : UniformKit enc η yBound minBox extra mul g e exp cw time)
    (hr : 0<r) (hn : r≤n) (hy : 1≤y) (up : y≤yBound) (b0 : 1<b)
    (width : wordBits cw (cols r n+b)≤b) :
    (n+2)^y+3*r+5+stride r (cols r n) b (cols r n+b) g*(r+1)≤journal b ∧
    journal b+mass r (cols r n)<2^b := by
  have base : degree g y≤exp := by
    rw [U.bound]
    unfold degree
    exact Nat.add_le_add_right (max_le_max le_rfl (Nat.add_le_add_right up _)) _
  have required : wordBits (degree g y+2) (cols r n+b)≤b :=
    (Nat.mul_le_mul_right _ ((Nat.add_le_add_right base 2).trans U.width_queue)).trans width
  exact queue_bounds hr hn (by unfold WMI.PivotCache.Seed.cols;omega) (Nat.le_add_right _ _) (Nat.le_add_left _ _) b0 hy required

/-- The ambient integer can have arbitrarily more bits than the
retained dimensions. Use the actual larger word in the local lease. -/
theorem outer_width {ambient cword : ℕ} (rank : r≤n) (keep : n≤ambient)
    (large : minimumFactor cw 2≤cword) :
    let b := wordBits cword ambient
    wordBits cw (cols r n+b)≤b := by
  intro b
  have size : cols r n≤(ambient+2)^2 := by
    have L : cols r n≤3*ambient := by unfold WMI.PivotCache.Seed.cols;omega
    exact L.trans (by nlinarith)
  exact (self_width_atLeast cw 2 cword large ambient (cols r n) size).1

theorem UniformKit.controls (U : UniformKit enc η yBound minBox extra mul g e exp cw time)
    (rank : r≤n) (width : wordBits cw (cols r n+b)≤b) :
    1<b ∧ 30<2^b ∧ GX.Net.Lane.planes r+1≤b ∧
      Radix.baseBits (2*cols r n)*8≤b ∧ extra g mul<2^b := by
  let N := cols r n+b
  have L : 7≤cw := (show 7≤16 by decide).trans U.width_radix
  have W7 : wordBits 7 N≤b := (Nat.mul_le_mul_right _ L).trans width
  have R : r≤N := by unfold N WMI.PivotCache.Seed.cols;omega
  obtain ⟨hb,big,planes⟩ := native_controls R W7
  have cwB : cw≤b := (Nat.le_mul_of_pos_right cw (by unfold logUnit;omega : 0<logUnit N)).trans width
  exact ⟨hb,big,planes,radix_width U.width_radix width,
    (U.width_text.trans cwB).trans_lt (Nat.lt_two_pow_self (n:=b))⟩

end
end WMI.Search.Build.Band.Clinic

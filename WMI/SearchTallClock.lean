import WMI.SearchTallLive

/-!
# Concrete accelerated instantiation and measured preprocessing bills

The single-tile shape is stated explicitly. Outside it `Recipe` is
an interface for a tiled multiplication, not an unproved assertion
that a square-size invocation has the required rectangular price.
-/
namespace WMI.Search.Gather.Tall
open WMI.RAM WMI.Packed WMI.Packed.Walk WMI.PivotCache WMI.StepTranspose
variable {b q H k a x y src stride line table d tile buf p : ℕ} {s t u : State b}
variable {K : Type} {enc : K ≃ Fin q} {ids : ℕ → ℕ} {hb : 2^H≤b}
variable {X : Fin a → Fin k → K}
variable [Field K] {r n y₀ lease up bank steps : ℕ} {C : Cache K r n} {R : Fin a → Fin n}
variable {A : Matrix (Fin y) (Fin k) K} {Y : Matrix (Fin k) (Fin a) K}
variable {T : Config} {inner : Cmd} {α time : ℝ} {N space : ℕ}
variable {quota : ℝ}
open WMI.PivotCache.CrossBlock
variable {off before valid base upL raw vt h fee L : ℕ} {W : Numeric.Warp} {M : Meta}
variable {origin : State b}

theorem post_bound (q a w : ℕ) :
    postCost q a w + 157 ≤ (270+50*q+12*q*q)*(1+a+w+a*w) := by
  unfold postCost Slice.maskedCost Slice.gatherCost Slice.rowCost TailRows.ticks
    addCost PlaneRect.rectCost PlaneRect.lineCost stripeCost IndexCopy.rectCost IndexCopy.lineCost
  linarith only [Nat.zero_le a,Nat.zero_le q,Nat.zero_le w,Nat.zero_le (a*w),
    Nat.zero_le (a*q),Nat.zero_le (w*q),Nat.zero_le (a*w*q),Nat.zero_le (q*q),
    Nat.zero_le (a*q*q),Nat.zero_le (w*q*q)]

theorem total_bound (q a k y H : ℕ) :
    overhead q a k y H (Rows.parts y (2^H)) + 129 ≤
    (470+170*q+12*q*q)*((area a y H+area a k H)*(H+1)+y*k) := by
  have h := post_bound q a (Rows.parts y (2^H))
  have L := Nat.two_pow_pos H
  have length := Rows.parts_le (n:=y) L
  have cells := packed_area a y _ L
  have cover : 1+a+Rows.parts y (2^H)+a*Rows.parts y (2^H) ≤
      (area a y H+area a k H)*(H+1)+y*k := by
    have base := Nat.le_mul_of_pos_right (area a y H+area a k H) (Nat.succ_pos H)
    rw [Nat.succ_eq_add_one H] at base
    unfold area at *
    have z := Nat.zero_le (a*y/(2^H))
    have t := Nat.zero_le (a*k/(2^H))
    omega
  have post := h.trans (Nat.mul_le_mul_left _ cover)
  unfold overhead
  linarith only [post,flow_bound q a k y H]

def Tile (g N b cw : ℕ) (T : Config) (a k y H : ℕ) :=
  WMI.Contract.wordBits cw N≤b ∧
  0<T.up ∧ T.up≤N+2 ∧
  y*k+k*Rows.parts a (2^H)≤ (N+2)^g ∧ T.lease ≤ (N+2)^g ∧
  y≤T.up ∧ k≤Nat.sqrt (T.up-1)+1 ∧ Rows.parts a (2^H)≤T.up

theorem accelerated (enc : K ≃ Fin q) (g : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ (inner : Cmd) (cw space : ℕ) (time : ℝ),
      0<cw ∧ 0<time ∧
      ∀ N b T a k y H, Tile g N b cw T a k y H →
      WMI.Contract.legalCode b (compile inner) ∧
      Recipe inner enc T b ((N+2)^space) a k y H (time*(T.up:ℝ)^(2+η/2)) := by
  obtain ⟨inner,cw,space,time,width,pos,_,base⟩ := (Call.accelerated enc g hη).1
  refine ⟨inner,cw,space,time,width,pos,?_⟩
  rintro N b T a k y H ⟨bits,lower,upper,count,lease,shape⟩
  obtain ⟨legal,invoke⟩ := base N b T.up (y*k+k*Rows.parts a (2^H))
    0 (y*k) y k (Rows.parts a (2^H)) bits lower upper count (by omega) le_rfl shape
  refine ⟨legal,?_⟩
  intro s args
  have low : (word b T.lease).val ≤ (N+2)^g := (Nat.mod_le _ _).trans lease
  obtain ⟨t,j,ptr,step,run,_,clock,result⟩ := invoke s _ args low
  exact ⟨_,_,_,_,run,clock,result⟩

end WMI.Search.Gather.Tall
